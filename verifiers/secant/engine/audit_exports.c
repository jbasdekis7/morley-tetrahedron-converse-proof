/* Additional endpoints for independent rational/predicate unit tests. */
__declspec(dllexport) void audit_metrics(Int *out) {
    out[0]=max_product;out[1]=max_endpoint;out[2]=max_root_input;out[3]=max_coefficient;
}
__declspec(dllexport) void audit_op(int op, Int a, Int b, Int c, Int d, Int *out) {
    Box p=box(a,b),q=box(c,d),v=zero();
    switch(op) {
      case 0: v=times(p,q); break;
      case 1: v=sq(p); break;
      case 2: v=sqrt_box(p); break;
      case 3: v=over_positive(p,q); break;
      case 4: v=divided_ratio(p,q); break;
      case 5: v=divide_int(p,c); break;
      case 6: v=plus(p,q); break;
      case 7: v=minus(p,q); break;
      case 8: v=scale(p,c); break;
      default: demand(0);
    }
    out[0]=v.lo;out[1]=v.hi;
}
__declspec(dllexport) int audit_row(Int *lo, Int *hi, Int *out) {
    Box a[3],s,h;
    for(int i=0;i<3;++i) a[i]=box(lo[i],hi[i]);
    if(!row_range(a,&s,&h))return 0;
    out[0]=s.lo;out[1]=s.hi;out[2]=h.lo;out[3]=h.hi;return 1;
}
__declspec(dllexport) int audit_system(Int *lo, Int *hi, int center, Int *out) {
    Box x[6],f[6],j[6][6];
    for(int i=0;i<6;++i)x[i]=box(lo[i],hi[i]);
    if(!system_bounds(x,f,j,center))return 0;
    for(int i=0;i<6;++i){
        out[2*i]=f[i].lo;out[2*i+1]=f[i].hi;
        for(int k=0;k<6;++k){
            int o=12+12*i+2*k;out[o]=j[i][k].lo;out[o+1]=j[i][k].hi;
        }
    }
    return 1;
}
#ifdef AUDIT_SECANT
__declspec(dllexport) int audit_secant(Int *lo, Int *hi, Int *center, Int *out) {
    Box x[6],c[6],j[6][6];
    for(int i=0;i<6;++i){x[i]=box(lo[i],hi[i]);c[i]=box(center[i],center[i]);}
    if(!secant_bounds(x,c,j))return 0;
    for(int i=0;i<6;++i)for(int k=0;k<6;++k){
        int o=12*i+2*k;out[o]=j[i][k].lo;out[o+1]=j[i][k].hi;
    }
    return 1;
}
#endif

/* Independent traversal. An explicit stack visits both closed children of each
   longest-coordinate split. Physical candidates must satisfy the order masks
   throughout. Count an exhausted depth or budget even on a shared boundary. */
typedef struct {Int lo[6],hi[6]; int depth;} Cell;
__declspec(dllexport) void audit_tree(const Int *lo,const Int *hi,int depth,Int budget,
                                      Int *counts,const int *order) {
    static Cell stack[64];
    demand(0<=depth && depth<63 && budget>0);
    int top=1;
    for(int i=0;i<6;i++){stack[0].lo[i]=lo[i];stack[0].hi[i]=hi[i];}
    stack[0].depth=depth;
    while(top) {
        Cell node=stack[--top];
        if(counts[15]==budget){counts[14]++;continue;}
        counts[15]++;
        int why=0;
        for(int i=0;i<6 && !why;i++)for(int j=i+1;j<6 && !why;j++){
            if(!(order[i]&(1<<j)))continue;
            if(node.lo[j]>node.lo[i])node.lo[i]=node.lo[j];
            if(node.hi[i]<node.hi[j])node.hi[j]=node.hi[i];
            if(node.lo[i]>node.hi[i]||node.lo[j]>node.hi[j])why=13;
        }
        if(!why)why=basic(node.lo,node.hi);
        Int a[6],b[6];
        if(!why) {
            why=contract(node.lo,node.hi,a,b);
            if(!why) {
                int tighter=0;
                for(int i=0;i<6;i++) {
                    demand(node.lo[i]<=a[i] && a[i]<=b[i] && b[i]<=node.hi[i]);
                    tighter |= (a[i]!=node.lo[i] || b[i]!=node.hi[i]);
                    node.lo[i]=a[i];node.hi[i]=b[i];
                }
                if(tighter)why=basic(node.lo,node.hi);
            }
        }
        if(why){counts[why]++;continue;}
        int k=0;
        for(int i=1;i<6;i++)if(node.hi[i]-node.lo[i]>node.hi[k]-node.lo[k])k=i;
        if(node.depth==0||node.hi[k]-node.lo[k]<=1){counts[0]++;continue;}
        node.depth--;
        Int mid=node.lo[k]+(node.hi[k]-node.lo[k])/2;
        demand(node.lo[k]<mid && mid<node.hi[k] && top+2<=64);
        stack[top]=node;stack[top++].lo[k]=mid;
        stack[top]=node;stack[top++].hi[k]=mid;
    }
}
