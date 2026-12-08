/* Replay only the supplied dyadic rectangles. Each accepted rectangle is
   checked on its own real interval before the shared finite grid is covered. */
#include "engine.c"
typedef struct {Box s,r[4];int seen,live;} RowBand;
typedef struct {State st;RowBand band[4][16];} Guided;
static unsigned long long row_evaluations,certified_rects;
__declspec(dllexport) void guide_counts(unsigned long long *p){p[0]=row_evaluations;p[1]=certified_rects;row_evaluations=certified_rects=0;}

static int den_for(int a){int d=1;while(2*d<=a)d*=2;return d;}
static int bandmask(int id,int m){int d=den_for(id),w=m/d;return ((1<<w)-1)<<((id-d)*w);}
static RowBand *rowband(Guided *v,int i,int id){
    RowBand *b=&v->band[i][id];if(b->seen)return b;
    int d=den_for(id),k=id-d;b->seen=1;++row_evaluations;
    v->st.m=d;bins(&v->st,i,k);b->s=v->st.sbin[i][k];b->live=v->st.ok[i][k];
    if(b->live)for(int j=0;j<4;j++)if(i!=j)b->r[j]=v->st.r[i][k][j];
    return b;
}
static int dead_pair(Guided *v,int e,int p,int t,int n){
    int i=pairs[e][0],j=pairs[e][1],k=pairs[5-e][0],l=pairs[5-e][1];
    RowBand *a=rowband(v,i,p),*b=rowband(v,j,t);
    if(!a->live||!b->live||3*a->s.lo>=4*b->s.hi||3*b->s.lo>=4*a->s.hi)return 1;
    Box x=intersect(a->r[j],b->r[i]);
    x=intersect(x,box(upper(a->s.lo,b->s.lo),isqrt_floor(4*a->s.hi*b->s.hi)+1));
    if(!validB(x))return 1;
    Box u=minus(a->r[k],b->r[k]),w=minus(a->r[l],b->r[l]);
    for(int h=0;h<n;h++)if(!sign_at(a->s,b->s,slice(x,h,n),u,w,1))return 0;
    return 1;
}
typedef struct {int m,live[4],bad[6][8],t[4];Int hi[4][8];} Allowed;
static int survives(Allowed *a,int i,Int total){
    if(i==4){++tries;return 24*total>23*unit;}
    int choices=a->live[i];
    for(int j=0;j<i;j++)choices&=~a->bad[edge_no[j][i]][a->t[j]];
    for(int b=0;b<a->m;b++)if(choices&(1<<b)){
        a->t[i]=b;if(survives(a,i+1,total+a->hi[i][b]))return 1;
    }
    return 0;
}
__declspec(dllexport) int guided(const Int *lo,const Int *hi,const int *o,int m,int n,int q,int adv,
        int reason,const int *ids,int number){
    if(!(m==1||m==2||m==4||m==8)||n<1||n>8||q<0||q>8||adv<0||adv>8||number<0)return 0;
    Guided v;v.st.n=n;v.st.probe=q;v.st.tensor=1;
    for(int e=0;e<6;e++)v.st.x[e]=box(lo[e],hi[e]);
    if(!frame(&v.st,o,adv))return reason==1&&number==0;
    if(reason!=2)return 0;
    Allowed s;s.m=m;Box fine[4][8];
    for(int i=0;i<4;i++){
        for(int k=1;k<2*m;k++)v.band[i][k].seen=0;
        s.live[i]=(1<<m)-1;
        for(int k=0;k<m;k++){fine[i][k]=slice(v.st.s[i],k,m);s.hi[i][k]=fine[i][k].hi;}
    }
    for(int e=0;e<6;e++)for(int a=0;a<m;a++){
        s.bad[e][a]=0;Box A=fine[pairs[e][0]][a];
        for(int b=0;b<m;b++){
            Box B=fine[pairs[e][1]][b];
            if(3*A.lo>=4*B.hi||3*B.lo>=4*A.hi)s.bad[e][a]|=1<<b;
        }
    }
    int w=2*m-1,prev=-1;
    for(int k=0;k<number;k++){
        int z=ids[k];if(z<=prev||z>=4*w+6*w*w)return 0;prev=z;++certified_rects;
        if(z<4*w){
            int i=z/w,band=1+z%w;if(rowband(&v,i,band)->live)return 0;
            s.live[i]&=~bandmask(band,m);
        }else{
            z-=4*w;int e=z/(w*w),p=1+(z/w)%w,t=1+z%w;
            if(!dead_pair(&v,e,p,t,n))return 0;
            int I=bandmask(p,m),J=bandmask(t,m);
            for(int a=0;a<m;a++)if(I&(1<<a))s.bad[e][a]|=J;
        }
    }
    return !survives(&s,0,0);
}
