/* Exact distance bounds with a common scale grid. Geometry uses U=2^20.
   The polynomial evaluator rounds outward to D=2^16 before its products. */
#include "hull_cover.c"
#include "extrema.h"
typedef __int128 Wide;
enum {D=65536, BMAX=8};
static const int edge_no[4][4]={{-1,0,1,2},{0,-1,3,4},{1,3,-1,5},{2,4,5,-1}};
static const int incid[4][3]={{0,1,2},{0,3,4},{1,3,5},{2,4,5}};
static unsigned long long signs,tries;
__declspec(dllexport) void counts(unsigned long long *p){p[0]=signs;p[1]=tries;signs=tries=0;}
static int validB(Box v){return v.lo<=v.hi;}
static Box small(Box b){return box(divide_floor(b.lo,16),divide_ceil(b.hi,16));}
static Box slice(Box a,int j,int n){
    return box(a.lo+(a.hi-a.lo)*j/n,a.lo+(a.hi-a.lo)*(j+1)/n);
}
typedef struct {Int h,t;Wide c;} Cubic;
static void cubic(Box v,Cubic b[4]){
    Int a=v.lo,z=v.hi,aa=a*a,az=a*z,zz=z*z;
    b[0]=(Cubic){3*a,3*aa,3*(Wide)aa*a};
    b[1]=(Cubic){2*a+z,aa+2*az,3*(Wide)aa*z};
    b[2]=(Cubic){a+2*z,zz+2*az,3*(Wide)a*zz};
    b[3]=(Cubic){3*z,3*zz,3*(Wide)zz*z};
}
static int quad_positive(Wide c,Wide w,Wide z,Box u,Box v,int tensor){
    if(tensor){
        Int ul[3]={2*u.lo,u.lo+u.hi,2*u.hi},vl[3]={2*v.lo,v.lo+v.hi,2*v.hi};
        Int us[3]={u.lo*u.lo,u.lo*u.hi,u.hi*u.hi},vs[3]={v.lo*v.lo,v.lo*v.hi,v.hi*v.hi};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)
            if(4*c+12*w*(us[i]+vs[j])-2*w*ul[i]*vl[j]-4*z*(ul[i]+vl[j])<=0)return 0;
        return 1;
    }
    if(2*w*u.lo<=z&&z<=2*w*u.hi&&2*w*v.lo<=z&&z<=2*w*v.hi)return w*c>z*z;
    for(int j=0;j<2;j++){
        Box p=j?v:u,q=j?u:v;
        for(int k=0;k<2;k++){
            Int t=k?p.hi:p.lo;Wide h=w*t+z;
            if(3*w*q.lo<=h&&h<=3*w*q.hi&&3*w*(c+3*w*t*t-2*z*t)<=h*h)return 0;
        }
    }
    for(int j=0;j<2;j++)for(int k=0;k<2;k++){
        Int a=j?u.hi:u.lo,b=k?v.hi:v.lo;
        if(c+w*(3*a*a+3*b*b-2*a*b)<=2*z*(a+b))return 0;
    }
    return 1;
}
static int sign_at(Box aa,Box bb,Box xx,Box uu,Box vv,int tensor){
    ++signs;
    Cubic ac[4],bc[4],xc[4];Box a=small(aa),b=small(bb),x=small(xx),u=small(uu),v=small(vv);
    cubic(a,ac);cubic(b,bc);cubic(x,xc);
    Int corner[4],linear[4];
    for(int j=0;j<4;j++){
        Int p=(j&1)?u.hi:u.lo,q=(j&2)?v.hi:v.lo;
        corner[j]=3*p*p+3*q*q-2*p*q;linear[j]=2*(p+q);
    }
    int pos=1,negv=1;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        Wide g=(Wide)ac[i].h*bc[j].h,A=(Wide)ac[i].t*bc[j].h,B=(Wide)ac[i].h*bc[j].t;
        Wide common=3*(3*ac[i].c*bc[j].h+3*ac[i].h*bc[j].c+2*(Wide)ac[i].t*bc[j].t-D*(A+B));
        Wide slope=3*D*g-8*(A+B),w=3*g,z=3*(A-B),l=0,h=0;
        for(int k=0;k<4;k++){
            Wide t=slope*xc[k].h+8*g*xc[k].t-9*(Wide)D*xc[k].c;
            if(!k||l>t)l=t;if(!k||h<t)h=t;
        }
        if(pos)pos=quad_positive(common+l,w,z,u,v,tensor);
        if(negv)for(int k=0;k<4;k++)
            if(common+h+w*corner[k]-z*linear[k]>=0){negv=0;break;}
        if(!pos&&!negv)return 0;
    }
    return pos?1:-1;
}
/* The two other entries in a row are p,q. Its diagonal equation is
   (p+q-s-x)^2 + 2(p-q)^2 = s-2(x-s)^2. */
typedef struct {Box a,b,rr;} Sector;
static Box nonnegB(Box v){return box(upper(0,v.lo),v.hi);}
static int tightenB(Box *a,Box b){*a=intersect(*a,b);return validB(*a);}
static int signed_sqrt(Box *b,Box z,int negative){
    if(z.hi<0)return 0;
    Box root=sqrt_box(nonnegB(z));
    return tightenB(b,negative?neg(root):root);
}
static int sectors(Box s,Box x,Box p,Box q,Sector out[4]){
    Box sx=plus(s,x),A=minus(plus(p,q),sx),B=minus(p,q),g=nonnegB(minus(x,s));
    if(!validB(g))return 0;
    Box R=nonnegB(minus(s,scale(sq(g),2)));
    if(!validB(R))return 0;
    Box c=minus(scale(p,2),sx),d=minus(scale(q,2),sx);int n=0;
    for(int k=0;k<4;k++){
        Box a=intersect(A,(k&1)?box(-4*unit,0):box(0,4*unit));
        Box b=intersect(B,(k&2)?box(-4*unit,0):box(0,4*unit));
        if(!validB(a)||!validB(b))continue;
        int good=1;
        for(int t=0;t<2;t++){
            if(!tightenB(&a,minus(c,b))||!tightenB(&a,plus(d,b))||
               !tightenB(&b,minus(c,a))||!tightenB(&b,minus(a,d))||
               !signed_sqrt(&a,minus(R,scale(sq(b),2)),k&1)||
               !signed_sqrt(&b,divide_int(minus(R,sq(a)),2),k&2)){good=0;break;}
        }
        if(good){Box r=intersect(R,plus(sq(a),scale(sq(b),2)));
            if(validB(r))out[n++]=(Sector){a,b,r};}
    }
    return n;
}
static int centered_sign(Box aa,Box bb,Box xx,Box range){
    ++signs;Cubic ac[4],bc[4],xc[4];cubic(small(aa),ac);cubic(small(bb),bc);cubic(small(xx),xc);
    Box band=small(range);int pos=1,negv=1;
    for(int j=0;j<4;j++)for(int i=0;i<4;i++){
        Wide g=(Wide)ac[i].h*bc[j].h,S=(Wide)ac[i].t*bc[j].h+(Wide)ac[i].h*bc[j].t;
        Wide c=3*(2*ac[i].c*bc[j].h+2*ac[i].h*bc[j].c+4*(Wide)ac[i].t*bc[j].t-D*S);
        Wide slope=3*D*g-8*S,w=3*g*D;
        for(int z=0;z<4;z++){
            Wide t=c+slope*xc[z].h+8*g*xc[z].t-9*(Wide)D*xc[z].c;
            if(t+w*band.lo<=0)pos=0;
            if(t+w*band.hi>=0)negv=0;
            if(!pos&&!negv)return 0;
        }
    }
    return pos?1:-1;
}
static Box quotientB(Box a,Box b){
    return box(divide_floor(a.lo*unit,a.lo<0?b.lo:b.hi),divide_ceil(a.hi*unit,a.hi<0?b.hi:b.lo));
}
static int centered_ok(Box a,Box b,Box x,Box p,Box q,Box r,Box v,int strong){
    Box irow[3]={x,p,q},jrow[3]={x,r,v},si,sj;
    if(!sharp_row(irow,&si)||!sharp_row(jrow,&sj)||!tightenB(&a,si)||!tightenB(&b,sj))return 0;
    Sector I[4],J[4];int ni=sectors(a,x,p,q,I),nj=sectors(b,x,r,v,J);
    Box u=minus(p,r),w=minus(q,v),yp=minus(plus(u,w),minus(a,b)),zp=minus(u,w);
    for(int i=0;i<ni;i++)for(int j=0;j<nj;j++){
        Sector H=I[i],K=J[j];Box y=intersect(minus(H.a,K.a),yp),z=intersect(minus(H.b,K.b),zp);
        if(!validB(y)||!validB(z))continue;
        Box norm=plus(sq(y),scale(sq(z),2));
        if(strong){
            Box dot=plus(times(H.a,K.a),scale(times(H.b,K.b),2));
            Box det=minus(times(H.a,K.b),times(H.b,K.a)),d2=sq(det);
            Box rs=plus(H.rr,K.rr),prod=times(H.rr,K.rr);
            Box dd=minus(prod,scale(d2,2));if(dd.hi<0)continue;
            Box root=sqrt_box(nonnegB(dd)),n=intersect(dot,neg(root)),m=intersect(dot,root);
            if(!validB(n)&&!validB(m))continue;
            dot=validB(n)?(validB(m)?box(n.lo,m.hi):n):m;
            if(!tightenB(&norm,minus(rs,scale(dot,2))))continue;
            Box h=sqrt_box(H.rr),k=sqrt_box(K.rr),t=sqrt_box(prod),den=plus(t,dot);
            if(den.lo>0&&!tightenB(&norm,plus(sq(minus(h,k)),quotientB(scale(d2,4),den))))continue;
            den=minus(t,dot);
            if(den.lo>0&&!tightenB(&norm,minus(sq(plus(h,k)),quotientB(scale(d2,4),den))))continue;
        }
        if(!centered_sign(a,b,x,norm))return 1;
    }
    return 0;
}
static int plausible(Box s,const Box x[3]){
    Int h=lower(s.hi,lower(x[0].hi,lower(x[1].hi,x[2].hi)));
    return s.lo<=h&&minimum_gap(h,x)<=0&&maximum_gap(s.lo,x)>=0;
}
static void squeeze(Box s,Box x[3],int k,int probes){
    Box old=x[k];Int lo=old.lo,hi=old.hi;
    for(int p=0;p<probes&&hi-lo>1;p++){
        Int b=(lo+hi)/2;x[k]=box(old.lo,b);
        if(plausible(s,x))hi=b;else lo=b;
    }
    Int l=lo;hi=old.hi;
    for(int p=0;p<probes&&hi-lo>1;p++){
        Int b=(lo+hi)/2;x[k]=box(b,old.hi);
        if(plausible(s,x))lo=b;else hi=b;
    }
    x[k]=box(l,hi);
}
static int restrict_order(Box *x,const int *o){
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(o[i]&(1<<j)){
        x[i].lo=upper(x[i].lo,x[j].lo);x[j].hi=lower(x[j].hi,x[i].hi);
        if(!validB(x[i])||!validB(x[j]))return 0;
    }
    return 1;
}
typedef struct {
    Box x[6],s[4],sbin[4][BMAX],r[4][BMAX][4];
    int m,n,probe,tensor,which[4],ok[4][BMAX],tests[6][BMAX][BMAX];
} State;
static int frame(State *v,const int *order,int advance){
    if(!restrict_order(v->x,order))return 0;
    for(int i=0;i<4;i++)v->s[i]=box(SLOW,SHIGH);
    for(int step=0;step<=advance;step++){
        Int L=0,H=unit,Tr=0;
        for(int i=0;i<4;i++){
            Box row[3],s;
            for(int j=0;j<3;j++)row[j]=v->x[incid[i][j]];
            if(!sharp_row(row,&s))return 0;
            v->s[i]=intersect(v->s[i],s);if(!validB(v->s[i]))return 0;
            L=upper(L,v->s[i].lo);H=lower(H,v->s[i].hi);
        }
        if(3*L>=4*H)return 0;
        for(int i=0;i<4;i++){
            v->s[i]=intersect(v->s[i],box(3*L/4,divide_ceil(4*H,3)));
            if(!validB(v->s[i]))return 0;Tr+=v->s[i].hi;
        }
        if(24*Tr<=23*unit)return 0;
        if(step==advance)break;
        for(int i=0;i<4;i++){
            Box row[3];for(int j=0;j<3;j++)row[j]=v->x[incid[i][j]];
            if(!plausible(v->s[i],row))return 0;
            for(int j=0;j<3;j++){
                squeeze(v->s[i],row,j,4);v->x[incid[i][j]]=row[j];
            }
        }
        if(!restrict_order(v->x,order))return 0;
    }
    return 1;
}
static void bins(State *v,int i,int b){
    Box s=slice(v->s[i],b,v->m),row[3];v->sbin[i][b]=s;
    for(int j=0;j<3;j++)row[j]=v->x[incid[i][j]];
    v->ok[i][b]=1;
    if(v->probe&&!plausible(s,row)){v->ok[i][b]=0;return;}
    for(int j=0;j<3;j++){
        if(v->probe)squeeze(s,row,j,v->probe);
        int e=incid[i][j];v->r[i][b][pairs[e][0]+pairs[e][1]-i]=row[j];
    }
}
static int pair_ok(State *st,int e,int h,int b){
    int *cache=&st->tests[e][h][b];if(*cache)return *cache>0;
    int i=pairs[e][0],j=pairs[e][1],k=pairs[5-e][0],l=pairs[5-e][1];
    Box a=st->sbin[i][h],d=st->sbin[j][b];
    Box x=intersect(st->r[i][h][j],st->r[j][b][i]);
    if(3*a.lo>=4*d.hi||3*d.lo>=4*a.hi){*cache=-1;return 0;}
    x=intersect(x,box(upper(a.lo,d.lo),isqrt_floor(4*a.hi*d.hi)+1));
    Box y=minus(st->r[i][h][k],st->r[j][b][k]),z=minus(st->r[i][h][l],st->r[j][b][l]);
    if(validB(x))for(int s=0;s<st->n;s++){
        Box part=slice(x,s,st->n);
        if(sign_at(a,d,part,y,z,st->tensor==1))continue;
        if(st->tensor>=2&&!centered_ok(a,d,part,st->r[i][h][k],st->r[i][h][l],
                    st->r[j][b][k],st->r[j][b][l],st->tensor>=3))continue;
        *cache=1;return 1;
    }
    *cache=-1;return 0;
}
static int viable(State *v,int i,Int trace){
    if(i==4){++tries;return 24*trace>23*unit;}
    for(int b=0;b<v->m;b++)if(v->ok[i][b]){
        int ok=1;
        for(int j=0;j<i;j++)if(!pair_ok(v,edge_no[j][i],v->which[j],b)){ok=0;break;}
        if(ok){v->which[i]=b;if(viable(v,i+1,trace+v->sbin[i][b].hi))return 1;}
    }
    return 0;
}
static int evaluate(const Int *lo,const Int *hi,const int *order,int m,int n,int q,int advance,int tensor,int *out){
    if(m<1||m>BMAX||n<1||n>16||q<0||q>12||advance<0||advance>8)__builtin_trap();
    State v;v.m=m;v.n=n;v.probe=q;v.tensor=tensor;
    for(int e=0;e<6;e++){v.x[e]=box(lo[e],hi[e]);for(int i=0;i<m;i++)for(int j=0;j<m;j++)v.tests[e][i][j]=0;}
    if(!frame(&v,order,advance))return 1;
    for(int i=0;i<4;i++)for(int j=0;j<m;j++)bins(&v,i,j);
    if(viable(&v,0,0))return 0;
    if(out){
        for(int i=0;i<4;i++)for(int j=0;j<m;j++)*out++=v.ok[i][j];
        for(int e=0;e<6;e++)for(int i=0;i<m;i++)for(int j=0;j<m;j++)*out++=v.tests[e][i][j]<0;
    }
    return 2;
}
__declspec(dllexport) int dist(const Int *lo,const Int *hi,const int *order,int m,int n,int q,int advance,int tensor){
    return evaluate(lo,hi,order,m,n,q,advance,tensor,0);
}
__declspec(dllexport) int proof(const Int *lo,const Int *hi,const int *order,int m,int n,int q,int advance,int tensor,int *out){
    return evaluate(lo,hi,order,m,n,q,advance,tensor,out);
}
__declspec(dllexport) int raw_sign(const Int *ends,int tensor){
    return sign_at(box(ends[0],ends[1]),box(ends[2],ends[3]),box(ends[4],ends[5]),
                   box(ends[6],ends[7]),box(ends[8],ends[9]),tensor);
}
__declspec(dllexport) int old_direct(const Int *lo,const Int *hi,const int *order){
    Box X[6];Int a[6],b[6];
    for(int e=0;e<6;e++)X[e]=box(lo[e],hi[e]);
    if(!restrict_order(X,order))return 13;
    for(int e=0;e<6;e++){a[e]=X[e].lo;b[e]=X[e].hi;}
    return basic(a,b);
}
