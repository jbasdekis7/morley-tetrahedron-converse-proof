/* Outward dyadic screening for the six off-diagonals of DKD. */
typedef long long Int;
typedef struct { Int lo, hi; } Box;
static const Int unit = 1LL << 20;
static const int faces[4][3] = {{0,1,3},{0,2,4},{1,2,5},{3,4,5}};
static const int pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static Int lower(Int a, Int b) { return a < b ? a : b; }
static Int upper(Int a, Int b) { return a > b ? a : b; }
static Box box(Int a, Int b) { Box x = {a,b}; return x; }
static Box scalar(Int n) { return box(n*unit,n*unit); }
static Box plus(Box a, Box b) { return box(a.lo+b.lo,a.hi+b.hi); }
static Box minus(Box a, Box b) { return box(a.lo-b.hi,a.hi-b.lo); }
static Box scale(Box a, Int n) { return box(n*a.lo,n*a.hi); }
static Int divide_floor(Int a, Int b) { return a/b - (a%b < 0); }
static Int divide_ceil(Int a, Int b) { return a/b + (a%b > 0); }
static Box times(Box a, Box b) {
    Int w=a.lo*b.lo, x=a.lo*b.hi, y=a.hi*b.lo, z=a.hi*b.hi;
    return box(divide_floor(lower(lower(w,x),lower(y,z)),unit),
               divide_ceil(upper(upper(w,x),upper(y,z)),unit));
}
static Box sq(Box a) {
    Int x=a.lo*a.lo, y=a.hi*a.hi;
    return box(a.lo<=0 && a.hi>=0 ? 0 : lower(x,y)/unit,divide_ceil(upper(x,y),unit));
}
static Box over_positive(Box a, Box b) {
    return times(a,box(unit*unit/b.hi,divide_ceil(unit*unit,b.lo)));
}
static Int isqrt_floor(Int n) {
    Int a=(Int)__builtin_sqrt((double)n);
    while ((a+1)*(a+1)<=n) ++a;
    while (a*a>n) --a;
    return a;
}
static Box sqrt_box(Box a) {
    Int x=isqrt_floor(a.lo*unit), y=isqrt_floor(a.hi*unit);
    return box(x,y+(y*y<a.hi*unit));
}
static int disjoint(Box a, Box b) { return a.lo>b.hi || b.lo>a.hi; }
static Box intersect(Box a, Box b) { return box(upper(a.lo,b.lo),lower(a.hi,b.hi)); }
static Box sum3(Box a, Box b, Box c) {return plus(plus(a,b),c);}
static Box zero(void) {return scalar(0);}
static Box neg(Box a) {return box(-a.hi,-a.lo);}
static Box divide_int(Box a,Int n) {return box(divide_floor(a.lo,n),divide_ceil(a.hi,n));}
static Int abs_bound(Box a) {return upper(-a.lo,a.hi);}
static Box variance3(Box x, Box y, Box z) {
    return sum3(sq(minus(x,y)),sq(minus(y,z)),sq(minus(z,x)));
}
static int row_basic(Box a[], Box *s, Box *root) {
    Box T=sum3(a[0],a[1],a[2]);
    Box h=minus(plus(scalar(1),scale(T,4)),scale(variance3(a[0],a[1],a[2]),16));
    if (h.hi<=unit) return 0;
    h.lo=upper(unit,h.lo); *root=sqrt_box(h);
    *s=divide_int(minus(plus(scalar(1),scale(T,2)),*root),6);
    return 1;
}
static int row_range(Box a[], Box *s, Box *root) {
    if(!row_basic(a,s,root))return 0;
    Box c[3],u[3],T=zero();int nonpoint=0;
    for(int i=0;i<3;++i){
        Int mid=(a[i].lo+a[i].hi)/2;
        c[i]=box(mid,mid);u[i]=minus(a[i],c[i]);T=plus(T,c[i]);
        nonpoint|=(a[i].lo!=a[i].hi);
    }
    if(!nonpoint)return 1;
    Box h0=minus(plus(scalar(1),scale(T,4)),scale(variance3(c[0],c[1],c[2]),16));
    if(h0.lo<=unit)return 1;
    h0=sqrt_box(h0);
    Box s0=divide_int(minus(plus(scalar(1),scale(T,2)),h0),6);
    Box lin=s0,delta=zero();
    for(int i=0;i<3;++i){
        Box z=minus(minus(scale(c[i],4),T),s0);
        lin=plus(lin,times(over_positive(scale(z,2),h0),u[i]));
        Box grad=minus(scalar(4),scale(minus(scale(c[i],3),T),32));
        delta=plus(delta,times(grad,u[i]));
    }
    Box var=variance3(u[0],u[1],u[2]);delta=minus(delta,scale(var,16));
    Box hsum=plus(h0,*root);
    /* Exact Taylor remainder after twice rationalizing sqrt(Delta).
       The first term is 16*var/(12*h0), the second delta^2/(12*h0*(h0+h)^2). */
    Box rem=divide_int(over_positive(plus(scale(var,16),over_positive(sq(delta),sq(hsum))),h0),12);
    *s=intersect(*s,plus(lin,rem));return s->lo<=s->hi;
}
static int diagonal(Box a[], Box *s) {
    Box h;
    if (!row_range(a,s,&h)) return 0;
    *s=intersect(*s,box(3*unit/16,unit/2));
    s->hi=lower(s->hi,lower(a[0].hi,lower(a[1].hi,a[2].hi)));
    return s->lo<=s->hi;
}

static Box det3(Box a[3][3]) {
    Box r=zero();
    for (int i=0;i<3;++i) {
        int j=(i+1)%3,k=(i+2)%3;
        r=plus(r,times(a[0][i],minus(times(a[1][j],a[2][k]),times(a[1][k],a[2][j]))));
    }
    return r;
}
static int same_sign_kernel(Box W[4][4]) {
    int positive=0,negative=0;
    for (int col=0;col<4;++col) {
        Box a[3][3]; int ix=0;
        for (int k=0;k<4;++k) if (k!=col) {
            for (int j=0;j<3;++j) a[j][ix]=minus(W[j][k],W[3][k]);
            ++ix;
        }
        Box v=det3(a);
        if (col%2) v=neg(v);
        positive+=(v.lo>0);negative+=(v.hi<0);
    }
    return !(positive&&negative);
}
static int forces_reflection(Box q[6],Box s[4]) {
    Box K[4][4],d[4];int nonsingular[6]={0};
    for (int i=0;i<4;++i) {d[i]=sqrt_box(s[i]);K[i][i]=scalar(1);}
    for (int e=0;e<6;++e) K[pairs[e][0]][pairs[e][1]]=K[pairs[e][1]][pairs[e][0]]=q[e];
    for (int e=0;e<6;++e) {
        int i=pairs[e][0],j=pairs[e][1],k=pairs[5-e][0],l=pairs[5-e][1];
        Box m=divide_int(plus(scalar(1),q[e]),2),h=divide_int(minus(q[e],scalar(1)),2);
        Box t=divide_int(plus(d[i],d[j]),2),w=divide_int(minus(d[i],d[j]),2);
        Box u=d[k],v=d[l],a=divide_int(plus(K[i][k],K[j][k]),2);
        Box x=divide_int(minus(K[i][k],K[j][k]),2),b=divide_int(plus(K[i][l],K[j][l]),2);
        Box y=divide_int(minus(K[i][l],K[j][l]),2),ht=scale(times(h,t),8);
        Box p[3]={times(m,t),plus(times(a,t),times(x,w)),plus(times(b,t),times(y,w))};
        Box U[3]={times(a,u),u,times(q[5-e],u)},V[3]={times(b,v),times(q[5-e],v),v};
        Box mult[3]={m,a,b},mat[3][3];
        for (int z=0;z<3;++z) {
            mat[z][0]=minus(times(scale(h,2),minus(plus(U[z],V[z]),scale(p[z],2))),times(ht,mult[z]));
            mat[z][1]=times(u,minus(minus(scale(U[z],3),V[z]),scale(p[z],2)));
            mat[z][2]=times(v,minus(minus(scale(V[z],3),U[z]),scale(p[z],2)));
        }
        mat[1][1]=minus(mat[1][1],plus(times(ht,t),divide_int(minus(minus(scalar(3),scale(sq(a),3)),sq(x)),2)));
        mat[2][2]=minus(mat[2][2],plus(times(ht,t),divide_int(minus(minus(scalar(3),scale(sq(b),3)),sq(y)),2)));
        Box D=det3(mat);
        nonsingular[e]=(D.lo>0||D.hi<0);
        if (nonsingular[e]&&nonsingular[5-e]) return 1;
    }
    return 0;
}

/* All represented variables are in [3/16,1]. Intermediate quantities in
   these formulas are below 100 in absolute value, within signed 64-bit products. */
#ifdef CHECK_NORMAL_GRAM
#include "quotient_geometry.h"
#include "quotient_divided.h"
#endif
static int basic(const Int *lo, const Int *hi) {
    Box W[4][4],d[4],edge[6],gap[4][4],q[6];
    Int sum=0,dmax=0,dmin=unit;
    for (int e=0;e<6;++e) {
        edge[e]=box(lo[e],hi[e]);
        int i=pairs[e][0],j=pairs[e][1];
        W[i][j]=W[j][i]=edge[e];
    }
    for (int i=0;i<4;++i) {
        Box a[3]; int h=0;
        for (int j=0;j<4;++j) if (j!=i) a[h++]=W[i][j];
        if (!diagonal(a,d+i)) return 1;
        W[i][i]=d[i];
        sum+=d[i].hi; dmax=upper(dmax,d[i].lo); dmin=lower(dmin,d[i].hi);
    }
    for (int e=0;e<6;++e) {
        int i=pairs[e][0],j=pairs[e][1];
        Box x=edge[e], t=times(d[i],d[j]);
        gap[i][j]=minus(x,d[i]); gap[j][i]=minus(x,d[j]);
        gap[i][j].lo=upper(gap[i][j].lo,0); gap[j][i].lo=upper(gap[j][i].lo,0);
        Box q2=over_positive(sq(x),t);
        if (q2.lo>=4*unit || q2.hi<=unit) return 3;
        q[e]=sqrt_box(intersect(q2,box(unit,4*unit)));
    }
#ifdef CHECK_NORMAL_GRAM
    if(excluded_normal_gram(q))return 11;
#endif
    for (int e=0;e<6;++e) {
        int i=pairs[e][0],j=pairs[e][1];
        Box A=gap[i][j],B=gap[j][i],v[4],norm=scalar(0);
        for (int k=0;k<4;++k) v[k]=minus(W[i][k],W[j][k]);
        for (int k=0;k<6;++k) norm=plus(norm,sq(minus(v[pairs[k][0]],v[pairs[k][1]])));
        Box rhs=sum3(over_positive(sq(A),d[i]),over_positive(sq(B),d[j]),
                      over_positive(times(edge[e],times(A,B)),times(d[i],d[j])));
        if (disjoint(norm,rhs)) return 5;
        Box gram=scalar(0);
        for (int k=0;k<6;++k) {
            int a=pairs[k][0],b=pairs[k][1];
            gram=plus(gram,times(minus(W[i][a],W[i][b]),minus(W[j][a],W[j][b])));
        }
        Box t=times(d[i],d[j]);
        if (disjoint(times(edge[e],minus(scale(t,3),sq(edge[e]))),scale(times(t,gram),2))) return 6;
    }
    if (!same_sign_kernel(W)) return 7;
    if (forces_reflection(q,d)) return 8;
#ifdef CHECK_NORMAL_GRAM
    if (excludes_divided(W,q,d)) return 12;
#endif
    return 0;
}

/* Enclose the residuals and their derivatives on positive-discriminant
   portions of a segment. The discriminants are concave, so any segment
   from a center with Delta>1 to a physical solution satisfies Delta>1. */
static int system_bounds(const Box x[6],Box F[6],Box J[6][6],int center) {
    Box W[4][4],Z[4][4],ds[4][6],s[4],h[4];
    for (int e=0;e<6;++e) W[pairs[e][0]][pairs[e][1]]=W[pairs[e][1]][pairs[e][0]]=x[e];
    for (int i=0;i<4;++i) {
        Box a[3],T=zero(); int n=0;
        for (int j=0;j<4;++j) if (j!=i) {a[n++]=W[i][j];T=plus(T,W[i][j]);}
        if (center && minus(plus(scalar(1),scale(T,4)),scale(variance3(a[0],a[1],a[2]),16)).lo<=unit) return 0;
        if (!row_range(a,s+i,h+i)) return 0;
        W[i][i]=s[i];
        Box rowsum=plus(T,s[i]);
        for (int j=0;j<4;++j){
            Box z=zero();for(int k=0;k<4;++k)if(k!=j)z=plus(z,minus(W[i][j],W[i][k]));
            Z[i][j]=intersect(z,minus(scale(W[i][j],4),rowsum));
        }
        for (int e=0;e<6;++e) {
            int j=pairs[e][0],k=pairs[e][1];
            ds[i][e]=(i==j||i==k)?over_positive(scale(Z[i][j+k-i],2),h[i]):zero();
        }
    }
    for (int e=0;e<6;++e) {
        int i=pairs[e][0],j=pairs[e][1];
        Box n=zero(),prod=times(s[i],s[j]);
        for (int l=0;l<6;++l) {
            int u=pairs[l][0],v=pairs[l][1];
            n=plus(n,times(minus(W[i][u],W[i][v]),minus(W[j][u],W[j][v])));
        }
        Box coeff=minus(scale(n,2),scale(x[e],3));
        F[e]=plus(times(x[e],sq(x[e])),times(prod,coeff));
        for (int k=0;k<6;++k) {
            int u=pairs[k][0],v=pairs[k][1];
            Box dn=plus(times(Z[j][i],ds[i][k]),times(Z[i][j],ds[j][k]));
            if (i==u||i==v) dn=plus(dn,Z[j][u+v-i]);
            if (j==u||j==v) dn=plus(dn,Z[i][u+v-j]);
            J[e][k]=plus(times(coeff,plus(times(s[i],ds[j][k]),times(s[j],ds[i][k]))),
                          scale(times(prod,dn),2));
            if (e==k) J[e][k]=plus(J[e][k],scale(minus(sq(x[e]),prod),3));
        }
    }
    return 1;
}

static double abs_f(double x) {return x<0 ? -x : x;}
/* Coefficients proposed by floating point can be arbitrary. Each row is
   scaled to 1-norm <=1 before the integer interval test uses it. */
static int precondition(Box jac[6][6],Box out[6][6]) {
    double a[6][12];
    for (int i=0;i<6;++i) for(int j=0;j<6;++j) {
        a[i][j]=(jac[i][j].lo+jac[i][j].hi)/(2.*unit); a[i][6+j]=(i==j);
    }
    for (int i=0;i<6;++i) {
        int pivot=i;
        for(int j=i+1;j<6;++j) if(abs_f(a[j][i])>abs_f(a[pivot][i])) pivot=j;
        if(abs_f(a[pivot][i])<1e-11) return 0;
        if(pivot!=i) for(int k=0;k<12;++k) {double v=a[pivot][k]; a[pivot][k]=a[i][k];a[i][k]=v;}
        double v=a[i][i];for(int k=0;k<12;++k)a[i][k]/=v;
        for(int j=0;j<6;++j) if(j!=i) {v=a[j][i];for(int k=0;k<12;++k)a[j][k]-=v*a[i][k];}
    }
    for (int i=0;i<6;++i) {
        double norm=0;for(int k=6;k<12;++k)norm+=abs_f(a[i][k]);
        if(!(norm>0))return 0;
        for(int k=0;k<6;++k) {Int b=(Int)(unit*a[i][6+k]/norm);out[i][k]=box(b,b);}
    }
    return 1;
}
#include "quotient_secant.h"
static int contract(const Int *lo,const Int *hi,Int *left,Int *right) {
    Box x[6],c[6],diff[6],base[6],jc[6][6],j[6][6],B[6][6],g[6],m[6][6];
    for (int i=0;i<6;++i) {
        x[i]=box(lo[i],hi[i]);Int mid=(lo[i]+hi[i])/2;c[i]=box(mid,mid);diff[i]=minus(x[i],c[i]);
        left[i]=lo[i];right[i]=hi[i];
    }
    if (!system_bounds(c,base,jc,1)||!secant_bounds(x,c,j))return 0;
    for (int i=0;i<6;++i) {
        Box mv=base[i];
        for (int k=0;k<6;++k) mv=plus(mv,times(j[i][k],diff[k]));
        if (mv.lo>0||mv.hi<0) return 9;
    }
    if(!precondition(jc,B))return 0;
    for(int i=0;i<6;++i) {
        g[i]=zero();
        for(int k=0;k<6;++k)g[i]=plus(g[i],times(B[i][k],base[k]));
        for(int l=0;l<6;++l){m[i][l]=zero();for(int k=0;k<6;++k)m[i][l]=plus(m[i][l],times(B[i][k],j[k][l]));}
    }
    for(int it=0;it<3;++it)for(int i=0;i<6;++i){
        Box h=neg(g[i]);
        for(int l=0;l<6;++l)if(l!=i)h=minus(h,times(m[i][l],diff[l]));
        Box p=m[i][i];
        if(disjoint(h,times(p,diff[i])))return 10;
        if(p.hi<0){p=neg(p);h=neg(h);}
        if(p.lo>=unit/1024) {
            /* Only quotients in [-1,1] can meet the current coordinate range.
               Endpoint divisions avoid an oversized reciprocal interval. */
            Box z;
            z.lo=divide_floor(h.lo*unit,h.lo<0?p.lo:p.hi);
            z.hi=divide_ceil(h.hi*unit,h.hi<0?p.hi:p.lo);
            diff[i]=intersect(diff[i],z);
            if(diff[i].lo>diff[i].hi)return 10;
        }
    }
    for(int i=0;i<6;++i){left[i]=c[i].lo+diff[i].lo;right[i]=c[i].hi+diff[i].hi;}
    return 0;
}
__declspec(dllexport) int screen(const Int *lo, const Int *hi) {
    int reason=basic(lo,hi);
    if(reason)return reason;
    Int a[6],b[6];
    reason=contract(lo,hi,a,b);
    if(reason)return reason;
    for(int i=0;i<6;++i)if(a[i]>lo[i]||b[i]<hi[i])return basic(a,b);
    return 0;
}

/* Finite depth-first covers. A stopped positive-volume leaf always counts
   as unresolved. The address of the first such leaf is retained for replay. */
static void subtree(Int *left,Int *right,int depth,Int *quota,Int *counts,Int *sample,const int *order) {
    if (*quota<=0) { ++counts[14]; return; }
    --*quota;
    Int lo[6],hi[6];for(int i=0;i<6;++i){lo[i]=left[i];hi[i]=right[i];}
    for(int i=0;i<6;++i) if(order[i])for(int j=i+1;j<6;++j)if(order[i]&(1<<j)) {
        lo[i]=upper(lo[i],lo[j]);hi[j]=lower(hi[j],hi[i]);
        if(lo[i]>hi[i]||lo[j]>hi[j]){++counts[13];return;}
    }
    int why=basic(lo,hi);
    if (why) { ++counts[why]; return; }
    Int a[6],b[6];
    why=contract(lo,hi,a,b);
    if (why) { ++counts[why]; return; }
    int changed=0;
    for (int i=0;i<6;++i) if(a[i]>lo[i]||b[i]<hi[i]) changed=1;
    if(changed && (why=basic(a,b))) {++counts[why]; return;}
    int e=0;
    for (int i=1;i<6;++i) if(b[i]-a[i]>b[e]-a[e])e=i;
    if(depth==0||b[e]-a[e]<=1) {
        if(!counts[0]) for(int i=0;i<6;++i){sample[i]=a[i];sample[6+i]=b[i];}
        ++counts[0]; return;
    }
    Int end=b[e],start=a[e],middle=(start+end)/2;
    b[e]=middle;subtree(a,b,depth-1,quota,counts,sample,order);
    b[e]=end;a[e]=middle;subtree(a,b,depth-1,quota,counts,sample,order);
}
__declspec(dllexport) void tree(Int *lo,Int *hi,int depth,Int budget,Int *counts,Int *sample,const int *order) {
    Int quota=budget;
    subtree(lo,hi,depth,&quota,counts,sample,order);
    counts[15]=budget-quota;
}

__declspec(dllexport) int derivative_bounds(const Int *lo,const Int *hi,Int *out) {
    Box x[6],f[6],j[6][6];
    for(int i=0;i<6;++i)x[i]=box(lo[i],hi[i]);
    if(!system_bounds(x,f,j,1))return 0;
    for(int i=0;i<6;++i) {
        out[2*i]=f[i].lo;out[2*i+1]=f[i].hi;
        for(int k=0;k<6;++k){int l=12+12*i+2*k;out[l]=j[i][k].lo;out[l+1]=j[i][k].hi;}
    }
    return 1;
}

/* Go through lexicographically maximal orbit representatives and count all
   labeled boxes using the orbit-stabilizer formula. */
__declspec(dllexport) void grid(int n,const int *perms,Int *counts,Int *labeled) {
    Int lo[6],hi[6];
    for (int a=0;a<n;++a) for (int b=0;b<=a;++b)
    for (int c=0;c<=b;++c) for (int d=0;d<=b;++d)
    for (int e=0;e<=b;++e) for (int f=0;f<=a;++f) {
        int v[6]={a,b,c,d,e,f},stab=0,rep=1;
        for (int k=0;k<24 && rep;++k) {
            int cmp=0;
            for (int i=0;i<6 && cmp==0;++i) cmp=v[i]-v[perms[6*k+i]];
            if (cmp<0) rep=0; else if (!cmp) ++stab;
        }
        if (!rep) continue;
        for (int i=0;i<6;++i) {
            lo[i]=3*unit/16+(13*unit/16)*v[i]/n;
            hi[i]=3*unit/16+divide_ceil((13*unit/16)*(v[i]+1),n);
        }
        int why=screen(lo,hi);++counts[why];labeled[why]+=24/stab;
    }
}
int DllMainCRTStartup(void *h, unsigned r, void *a) { return 1; }
