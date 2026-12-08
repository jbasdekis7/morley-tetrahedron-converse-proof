/* Replay a supplied terminal kind and a fixed number of contractions.
   The certificate replay supplies all dual row choices from its input. */
#include "hull_cover.c"

static int frame_or_matrix(const Int *lo, const Int *hi, Int *rows) {
    Box p[4][4], g[4][4], s[4];
    Int max_lo = 0, min_hi = unit, trace = 0;
    int large[4] = {0};
    for (int e=0; e<6; ++e) {
        int i=pairs[e][0], j=pairs[e][1];
        p[i][j]=p[j][i]=box(lo[e],hi[e]);
    }
    for (int i=0; i<4; ++i) {
        Box a[3]; int n=0;
        for (int j=0; j<4; ++j) if (j!=i) a[n++]=p[i][j];
        if (!diagonal(a,&s[i])) return 1;
        max_lo=upper(max_lo,s[i].lo);
        min_hi=lower(min_hi,s[i].hi);
    }
    if (3*max_lo>=4*min_hi) return 1;
    for (int i=0; i<4; ++i) {
        s[i]=intersect(s[i],box(3*max_lo/4,divide_ceil(4*min_hi,3)));
        p[i][i]=s[i];
        g[i][i]=neg(scale(s[i],2));
        trace+=s[i].hi;
    }
    if (24*trace<=23*unit) return 1;
    for (int e=0; e<6; ++e) {
        int i=pairs[e][0], j=pairs[e][1];
        Box q=intersect(over_positive(sq(p[i][j]),times(s[i],s[j])),box(unit,4*unit));
        if (q.lo>=4*unit || q.hi<=unit ||
            q.lo+8*(s[i].lo+s[j].lo-p[i][j].hi)>4*unit) return 1;
        if (q.hi>3*unit) large[i]=large[j]=1;
        g[i][j]=g[j][i]=times(p[i][j],minus(q,scalar(3)));
    }
    for (int i=0; i<4; ++i) if (!large[i]) return 1;
    for (int r=0; r<10; ++r) for (int j=0; j<4; ++j) {
        Box a=r<6 ? minus(p[pairs[r][0]][j],p[pairs[r][1]][j]) : g[r-6][j];
        rows[8*r+j]=a.lo;
        rows[8*r+4+j]=-a.hi;
    }
    return 2;
}

__declspec(dllexport) int verify_geometry(const Int *lo, const Int *hi,
        const int *order, int op, Int *rows) {
    Int a[6], b[6], left[6], right[6];
    for (int i=0; i<6; ++i) {a[i]=lo[i]; b[i]=hi[i];}
    for (int i=0; i<6; ++i) for (int j=i+1; j<6; ++j) if (order[i]&(1<<j)) {
        a[i]=upper(a[i],a[j]); b[j]=lower(b[j],b[i]);
        if (a[i]>b[i] || a[j]>b[j]) return op==13;
    }
    for (int t=0; t<op/16; ++t) {
        if (contract(a,b,left,right)) return 0;
        for (int i=0; i<6; ++i) {a[i]=left[i]; b[i]=right[i];}
    }
    int r=op%16;
    if (r==2) return frame_or_matrix(a,b,rows);
    if (r==9 || r==10) return contract(a,b,left,right)==r;
    return basic(a,b)==r;
}
