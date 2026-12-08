/* Terminal data only. The final integer separation is checked in the Python replay. */
#include "hull_cover.c"

__declspec(dllexport) int anchor_rows(const Int *lo,const Int *hi,const int *order,int anchor,Int *out) {
    Box x[6],c[6],f[6],center_j[6][6],j[6][6];
    for(int i=0;i<6;++i) x[i]=box(lo[i],hi[i]);
    for(int i=0;i<6;++i) for(int k=i+1;k<6;++k) if(order[i]&(1<<k)){
        x[i].lo=upper(x[i].lo,x[k].lo);
        x[k].hi=lower(x[k].hi,x[i].hi);
        if(x[i].lo>x[i].hi||x[k].lo>x[k].hi) return 0;
    }
    for(int i=0;i<6;++i){
        Int mid=(x[i].lo+x[i].hi)/2;
        Int vertex=((anchor-1)&(1<<i))?x[i].hi:x[i].lo;
        Int a=anchor==0?mid:(anchor<=64?vertex:(mid+vertex)/2);
        c[i]=box(a,a);
    }
    if(!system_bounds(c,f,center_j,1)||!secant_bounds(x,c,j)) return 0;
    for(int i=0;i<6;++i) for(int sign=0;sign<2;++sign){
        Box b=sign?neg(f[i]):f[i];
        for(int mask=0;mask<64;++mask){
            Int a=b.lo*unit;
            for(int k=0;k<6;++k){
                Int d=((mask>>k)&1 ? x[k].hi : x[k].lo)-c[k].lo;
                Box m=sign?neg(j[i][k]):j[i][k];
                a+=d*(d>=0?m.lo:m.hi);
            }
            out[(2*i+sign)*64+mask]=a;
        }
    }
    return 1;
}
