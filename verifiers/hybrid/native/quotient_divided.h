/* For e=q_ij-1>0, write r_i-r_j=e v, v_b=d_b t_b. The triangle
   inequalities give |t_b|<=1, with t_i=-1, t_j=+1. All four Gram
   products with v are linear in the two remaining t coordinates. */
static Box divided_ratio(Box a,Box b) {
    /* The caller has checked that b excludes zero. Clamp to [-1,1]
       after forming the quotient by exact division of integer endpoints. */
    if(b.hi<0){a=neg(a);b=neg(b);}
    return box(divide_floor(a.lo*unit,a.lo<0?b.lo:b.hi),
               divide_ceil(a.hi*unit,a.hi<0?b.hi:b.lo));
}
static int excludes_divided(Box W[4][4],const Box q[6],const Box s[4]) {
    Box K[4][4],d[4],Z[4][4];
    for(int i=0;i<4;++i) {
        d[i]=sqrt_box(s[i]);K[i][i]=scalar(1);
        for(int b=0;b<4;++b){
            Z[i][b]=zero();
            for(int a=0;a<4;++a)if(b!=a)Z[i][b]=plus(Z[i][b],minus(W[i][b],W[i][a]));
        }
    }
    for(int u=0;u<6;++u)K[pairs[u][0]][pairs[u][1]]=K[pairs[u][1]][pairs[u][0]]=q[u];
    for(int u=0;u<6;++u){
        int i=pairs[u][0],j=pairs[u][1],b[2]={pairs[5-u][0],pairs[5-u][1]};
        Box A[4][2],y[4],t[2]={box(-unit,unit),box(-unit,unit)};
        Box inc=minus(q[u],scalar(1)),w=divide_int(times(inc,plus(q[u],scalar(2))),2);
        for(int h=0;h<4;++h){
            y[h]=minus(times(Z[h][i],d[i]),times(Z[h][j],d[j]));
            if(h==i)y[h]=plus(y[h],times(d[i],w));
            if(h==j)y[h]=minus(y[h],times(d[j],w));
            for(int k=0;k<2;++k){
                A[h][k]=times(Z[h][b[k]],d[b[k]]);
                if(h==b[k]){
                    Box p=K[h][i],r=K[h][j];
                    Box c=divide_int(minus(scalar(3),sum3(sq(p),times(p,r),sq(r))),2);
                    A[h][k]=minus(A[h][k],times(d[h],c));
                }
            }
        }
        for(int k=0;k<2;++k)if(inc.lo>0){
            t[k]=intersect(t[k],divided_ratio(minus(K[i][b[k]],K[j][b[k]]),inc));
            if(t[k].lo>t[k].hi)return 1;
        }
        for(int h=0;h<4;++h){
            for(int k=0;k<2;++k){
                Box r=minus(y[h],times(A[h][1-k],t[1-k]));
                if(disjoint(r,times(A[h][k],t[k])))return 1;
                if(A[h][k].lo>0||A[h][k].hi<0){
                    t[k]=intersect(t[k],divided_ratio(r,A[h][k]));
                    if(t[k].lo>t[k].hi)return 1;
                }
            }
        }
        for(int h=0;h<4;++h)for(int k=h+1;k<4;++k){
            Box D=minus(times(A[h][0],A[k][1]),times(A[k][0],A[h][1]));
            if(D.lo<=0&&D.hi>=0)continue;
            Box N[2]={minus(times(y[h],A[k][1]),times(y[k],A[h][1])),
                      minus(times(A[h][0],y[k]),times(A[k][0],y[h]))};
            for(int a=0;a<2;++a){
                t[a]=intersect(t[a],divided_ratio(N[a],D));
                if(t[a].lo>t[a].hi)return 1;
            }
        }
        Box v[4],norm=zero();v[i]=neg(d[i]);v[j]=d[j];
        for(int k=0;k<2;++k)v[b[k]]=times(d[b[k]],t[k]);
        for(int h=0;h<6;++h)norm=plus(norm,sq(minus(v[pairs[h][0]],v[pairs[h][1]])));
        if(disjoint(norm,plus(q[u],scalar(2))))return 1;
    }
    return 0;
}
