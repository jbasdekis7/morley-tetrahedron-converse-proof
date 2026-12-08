/* Auditing arithmetic for the archived predicates. Represent endpoints as binary
   integers at scale 2^20. Evaluate endpoint products in signed 128 bits and check
   that the original signed 64-bit evaluation fits. Clang's traps cover all the
   original predicates, counters, square-root corrections and endpoint division. */
typedef long long Int;
typedef __int128 Wide;
typedef struct { Int lo, hi; } Box;
static const Int unit = 1048576LL;
static const int faces[4][3] = {{0,1,3},{0,2,4},{1,2,5},{3,4,5}};
static const int pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static Int max_product, max_endpoint, max_root_input, max_coefficient;

static void demand(int ok) { if (!ok) __builtin_trap(); }
static Int lower(Int a, Int b) { return a <= b ? a : b; }
static Int upper(Int a, Int b) { return a >= b ? a : b; }
static Int mag(Int v) { demand(v != (-9223372036854775807LL-1)); return v < 0 ? -v : v; }

static Int product64(Int a, Int b) {
    Wide v = (Wide)a * (Wide)b;
    demand(-((Wide)9223372036854775807LL) <= v && v <= (Wide)9223372036854775807LL);
    Int r = (Int)v;
    max_product = upper(max_product, mag(r));
    return r;
}
static Box box(Int a, Int b) {
    max_endpoint = upper(max_endpoint,upper(mag(a),mag(b)));
    Box r = {a,b};
    return r;
}
static Box scalar(Int n) { Int a = product64(n,unit); return box(a,a); }
static Box plus(Box a, Box b) { return box(a.lo+b.lo,a.hi+b.hi); }
static Box minus(Box a, Box b) { return box(a.lo-b.hi,a.hi-b.lo); }
static Box scale(Box a, Int n) {
    demand(n >= 0);
    return box(product64(a.lo,n),product64(a.hi,n));
}
static Int divide_floor(Int a, Int b) {
    demand(b > 0);
    return a < 0 ? -1-((-1-a)/b) : a/b;
}
static Int divide_ceil(Int a, Int b) {
    demand(b > 0);
    return a > 0 ? 1+(a-1)/b : a/b;
}
static Box times(Box a, Box b) {
    demand(a.lo <= a.hi && b.lo <= b.hi);
    Int low, high;
    /* Monotone half-line cases and the two sign-changing intervals. The
       largest absolute product also bounds unused corner products in C. */
    product64(upper(mag(a.lo),mag(a.hi)), upper(mag(b.lo),mag(b.hi)));
    if (a.lo >= 0) {
        low=product64(a.lo,b.lo); high=product64(a.hi,b.hi);
        if (b.lo < 0) low=product64(a.hi,b.lo);
        if (b.hi < 0) high=product64(a.lo,b.hi);
    } else if (a.hi <= 0) {
        low=product64(a.lo,b.hi); high=product64(a.hi,b.lo);
        if (b.hi < 0) low=product64(a.hi,b.hi);
        if (b.lo < 0) high=product64(a.lo,b.lo);
    } else {
        low=lower(product64(a.lo,b.hi),product64(a.hi,b.lo));
        high=upper(product64(a.lo,b.lo),product64(a.hi,b.hi));
    }
    return box(divide_floor(low,unit),divide_ceil(high,unit));
}
static Box sq(Box a) {
    demand(a.lo <= a.hi);
    Int large = upper(mag(a.lo),mag(a.hi));
    Int small = a.lo >= 0 ? a.lo : (a.hi <= 0 ? -a.hi : 0);
    return box(divide_floor(product64(small,small),unit),
               divide_ceil(product64(large,large),unit));
}
static Box over_positive(Box a,Box b) {
    demand(b.lo > 0 && b.lo <= b.hi);
    Int numerator=product64(unit,unit);
    Box reciprocal=box(divide_floor(numerator,b.hi),divide_ceil(numerator,b.lo));
    return times(a,reciprocal);
}
static Int isqrt_floor(Int n) {
    demand(n >= 0);
    if (n < 2) return n;
    max_root_input=upper(max_root_input,n);
    /* Integer Newton starting from a power of two above sqrt(n). */
    unsigned bits=64-__builtin_clzll((unsigned long long)n);
    Int a=1LL<<((bits+1)/2), b=(a+n/a)/2;
    while (b<a) {a=b; b=(a+n/a)/2;}
    demand(product64(a,a)<=n && product64(a+1,a+1)>n);
    return a;
}
static Box sqrt_box(Box a) {
    demand(0 <= a.lo && a.lo <= a.hi);
    Int lo=product64(a.lo,unit),hi=product64(a.hi,unit);
    Int l=isqrt_floor(lo),r=isqrt_floor(hi);
    return box(l,r+(product64(r,r)!=hi));
}
