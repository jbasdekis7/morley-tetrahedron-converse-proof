/* The four coordinates consist of the candidate diagonal r and three edge intervals.
   Endpoints and r use the same positive dyadic denominator, unit. */
static Int minimum_gap(Int r, const Box a[3]) {
    Box b[3];
    for (int j=0;j<3;++j) b[j]=box(upper(r,a[j].lo),a[j].hi);
    Int last=r;
    for (int j=0;j<3;++j) for (int side=0;side<2;++side) {
        Int t=side ? b[j].hi : b[j].lo;
        Int total=r;
        for (int k=0;k<3;++k) total+=lower(upper(t,b[k].lo),b[k].hi);
        if (4*t<=total && last<t) last=t;
    }
    Int denominator=1, sum=r, squares=r*r;
    for (int j=0;j<3;++j) {
        Int fixed;
        if (b[j].lo>last) fixed=b[j].lo;
        else if (b[j].hi<=last) fixed=b[j].hi;
        else continue;
        ++denominator;
        sum+=fixed;
        squares+=fixed*fixed;
    }
    Int checked=r*denominator;
    for (int j=0;j<3;++j) checked+=lower(upper(sum,denominator*b[j].lo),denominator*b[j].hi);
    if (checked!=4*sum) __builtin_trap();
    return 4*(denominator*squares-sum*sum)-denominator*r*unit;
}

static Int maximum_gap(Int r, const Box a[3]) {
    Int best=-r*unit;
    for (int bits=0;bits<8;++bits) {
        Int sum=r, squares=r*r;
        for (int j=0;j<3;++j) {
            Int v=(bits&(1<<j)) ? a[j].hi : upper(r,a[j].lo);
            sum+=v;
            squares+=v*v;
        }
        best=upper(best,4*squares-sum*sum-r*unit);
    }
    return best;
}

static int sharp_row(Box a[3], Box *s) {
    Int lo=3*unit/16,hi=lower(unit/2,lower(a[0].hi,lower(a[1].hi,a[2].hi)));
    for (int j=0;j<3;++j) if (a[j].lo>a[j].hi || a[j].hi>unit || a[j].lo<0) __builtin_trap();
    if (hi<lo || minimum_gap(hi,a)>0 || maximum_gap(lo,a)<=0) return 0;
    Int left=lo,right=hi;
    while (right-left>1) {
        Int t=(left+right)/2;
        if (minimum_gap(t,a)>=0) left=t;
        else right=t;
    }
    s->lo=left;
    left=lo;right=hi;
    while (right-left>1) {
        Int t=(left+right)/2;
        if (maximum_gap(t,a)<=0) right=t;
        else left=t;
    }
    s->hi=right;
    return s->lo<=s->hi;
}
