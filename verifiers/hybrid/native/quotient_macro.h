/* Independently walk a prefix of a verified tree. Zero delegates just that
   box to ordinary depth-limited search. No decision code asserts closure. */
static int macro_node(Int lo[6],Int hi[6],const int order[6],
        const unsigned char *code,int length,int *pos,int fuel,Int *stats) {
    if(*pos>=length||fuel<0)return 0;
    int op=code[(*pos)++];++stats[0];
    if(op==0){
        Int counts[16]={0},sample[12],quota=200000;
        subtree(lo,hi,fuel,&quota,counts,sample,order);
        stats[1]+=200000-quota;++stats[2];
        return counts[0]==0&&counts[14]==0;
    }
    Int l[6],h[6],a[6],b[6];
    for(int i=0;i<6;++i){l[i]=lo[i];h[i]=hi[i];}
    for(int i=0;i<6;++i)for(int j=i+1;j<6;++j)if(order[i]&(1<<j)){
        l[i]=upper(l[i],l[j]);h[j]=lower(h[j],h[i]);
        if(l[i]>h[i]||l[j]>h[j])return op==13;
    }
    if(op<32){
        if(op==9||op==10)return contract(l,h,a,b)==op;
        if(op>16)return contract(l,h,a,b)==0&&basic(a,b)==op-16;
        return op>0&&basic(l,h)==op;
    }
    if(op!=32&&op!=40)return 0;
    if(op==40){
        if(contract(l,h,a,b))return 0;
    }else for(int i=0;i<6;++i){a[i]=l[i];b[i]=h[i];}
    int axis=0;for(int i=1;i<6;++i)if(b[i]-a[i]>b[axis]-a[axis])axis=i;
    Int end=b[axis],mid=(a[axis]+end)/2;
    if(mid<=a[axis]||mid>=end)return 0;
    b[axis]=mid;if(!macro_node(a,b,order,code,length,pos,fuel-1,stats))return 0;
    b[axis]=end;a[axis]=mid;return macro_node(a,b,order,code,length,pos,fuel-1,stats);
}
__declspec(dllexport) int macro_root(Int lo[6],Int hi[6],const int order[6],
        const unsigned char *code,int length,Int *stats) {
    int pos=0;return macro_node(lo,hi,order,code,length,&pos,64,stats)?pos:-1;
}
