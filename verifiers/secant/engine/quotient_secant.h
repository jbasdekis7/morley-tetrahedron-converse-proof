/* Exact two-point factorization. The x endpoint is the prospective
   physical root, while c only has to satisfy the four diagonal identities. */
static Box average(Box a,Box b){return divide_int(plus(a,b),2);}
static Box gram4(Box *p,Box *q) {
    Box sum=zero();
    for(int b=0;b<6;++b){int u=pairs[b][0],v=pairs[b][1];
        sum=plus(sum,times(minus(p[u],p[v]),minus(q[u],q[v])));}
    return sum;
}
static int secant_bounds(const Box x[6],const Box c[6],Box j[6][6]) {
    Box X[4][4],C[4][4],V[4][4],Z[4][4],ds[4][6];
    for(int k=0;k<6;++k){
        int a=pairs[k][0],b=pairs[k][1];
        X[a][b]=X[b][a]=x[k];C[a][b]=C[b][a]=c[k];
    }
    for(int a=0;a<4;++a){
        Box ax[3],ac[3],hx,hc;int l=0;
        for(int b=0;b<4;++b)if(a!=b){ax[l]=X[a][b];ac[l]=C[a][b];++l;}
        if(!row_range(ax,&X[a][a],&hx)||!row_basic(ac,&C[a][a],&hc))return 0;
        X[a][a]=intersect(X[a][a],box(3*unit/16,unit/2));
        X[a][a].hi=lower(X[a][a].hi,lower(ax[0].hi,lower(ax[1].hi,ax[2].hi)));
        if(X[a][a].lo>X[a][a].hi)return 0;
        Box h=average(hx,hc);
        for(int b=0;b<4;++b)V[a][b]=average(X[a][b],C[a][b]);
        for(int b=0;b<4;++b){
            Z[a][b]=zero();for(int t=0;t<4;++t)if(t!=b)Z[a][b]=plus(Z[a][b],minus(V[a][b],V[a][t]));
        }
        for(int k=0;k<6;++k){
            int b=pairs[k][0],l=pairs[k][1];
            ds[a][k]=(a==b||a==l)?over_positive(scale(Z[a][b+l-a],2),h):zero();
        }
    }
    for(int e=0;e<6;++e) {
        int a=pairs[e][0],b=pairs[e][1];Box m=V[a][b];
        Box coeff=minus(plus(gram4(X[a],X[b]),gram4(C[a],C[b])),scale(m,3));
        Box meanprod=average(times(X[a][a],X[b][b]),times(C[a][a],C[b][b]));
        Box slope=minus(sum3(sq(x[e]),times(x[e],c[e]),sq(c[e])),scale(meanprod,3));
        for(int k=0;k<6;++k){
            int u=pairs[k][0],v=pairs[k][1];
            Box dn=plus(times(Z[b][a],ds[a][k]),times(Z[a][b],ds[b][k]));
            if(a==u||a==v)dn=plus(dn,Z[b][u+v-a]);
            if(b==u||b==v)dn=plus(dn,Z[a][u+v-b]);
            Box dd=plus(times(V[a][a],ds[b][k]),times(V[b][b],ds[a][k]));
            j[e][k]=plus(times(coeff,dd),scale(times(meanprod,dn),2));
            if(e==k)j[e][k]=plus(j[e][k],slope);
        }
    }
    return 1;
}
