/* H is the Gram matrix of four unit vectors with positive kernel.
   After projecting out vectors i,j, the remaining vectors point in
   opposite directions. The scaled Schur complement has rank one. */
static int excluded_normal_gram(const Box q[6]) {
    Box h[4][4];
    int row_has_negative[4]={0,0,0,0},large=0;
    for(int i=0;i<4;++i)h[i][i]=scalar(1);
    for(int e=0;e<6;++e) {
        Box inc=minus(q[e],scalar(1));
        Box g=intersect(box(-unit,unit),minus(scalar(1),divide_int(times(sq(inc),plus(q[e],scalar(2))),2)));
        int i=pairs[e][0],j=pairs[e][1];
        h[i][j]=h[j][i]=g;
        if(g.lo<0)row_has_negative[i]=row_has_negative[j]=1;
        if(3*g.lo<=-unit)large=1;
    }
    if(!large)return 1;
    for(int i=0;i<4;++i)if(!row_has_negative[i])return 1;
    for(int e=0;e<6;++e) {
        int i=pairs[e][0],j=pairs[e][1],k=pairs[5-e][0],l=pairs[5-e][1];
        Box a=h[i][j],b=h[i][k],c=h[i][l],den=minus(scalar(1),sq(a));
        Box u=minus(h[j][k],times(a,b)),v=minus(h[j][l],times(a,c));
        Box m=minus(times(den,minus(scalar(1),sq(b))),sq(u));
        Box n=minus(times(den,minus(scalar(1),sq(c))),sq(v));
        if(m.hi<=0||n.hi<=0)return 1;
        m.lo=upper(m.lo,0);n.lo=upper(n.lo,0);
        Box z=minus(times(den,minus(h[k][l],times(b,c))),times(u,v));
        if(z.lo>=0)return 1;
        z.hi=lower(z.hi,0);
        if(disjoint(sq(z),times(m,n)))return 1;
    }
    return 0;
}
