uint4 minus_n(uint4 a,uint4 n) {
    uint b0=a.x<n.x;
    uint b1=a.y<n.y || (a.y==n.y && b0);
    uint b2=a.z<n.z || (a.z==n.z && b1);
    return (uint4)(a.x-n.x,a.y-n.y-b0,a.z-n.z-b1,a.w-n.w-b2);
}
int ge_n(uint4 a,uint4 b) {
    if(a.w!=b.w)return a.w>b.w;
    if(a.z!=b.z)return a.z>b.z;
    if(a.y!=b.y)return a.y>b.y;
    return a.x>=b.x;
}
uint4 double_mod(uint4 a,uint4 n) {
    uint carry=a.w>>31;
    uint4 d=(a<<1)|(uint4)(0,a.x>>31,a.y>>31,a.z>>31);
    return carry||ge_n(d,n)?minus_n(d,n):d;
}
uint4 mont_square(uint4 aa,uint4 nn,uint neginv) {
    uint a[4]={aa.x,aa.y,aa.z,aa.w};
    uint n[4]={nn.x,nn.y,nn.z,nn.w};
    uint t[6]={0,0,0,0,0,0};
    #pragma unroll
    for(int i=0;i<4;i++){
        ulong carry=0;
        #pragma unroll
        for(int j=0;j<4;j++){
            ulong v=(ulong)a[j]*a[i]+t[j]+carry;
            t[j]=(uint)v;carry=v>>32;
        }
        ulong z=(ulong)t[4]+carry;t[4]=(uint)z;t[5]=(uint)(z>>32);
        uint m=t[0]*neginv;carry=0;
        #pragma unroll
        for(int j=0;j<4;j++){
            ulong v=(ulong)m*n[j]+t[j]+carry;
            if(j)t[j-1]=(uint)v;
            carry=v>>32;
        }
        z=(ulong)t[4]+carry;t[3]=(uint)z;t[4]=t[5]+(uint)(z>>32);
    }
    uint4 out=(uint4)(t[0],t[1],t[2],t[3]);
    return t[4]||ge_n(out,nn)?minus_n(out,nn):out;
}
__kernel void fermat2(__global const uint4* ns,__global const uint4* identities,uint count,__global uchar* flags){
    uint id=get_global_id(0);if(id>=count)return;
    uint4 n=ns[id];uint4 one=identities[id];
    uint w[4]={n.x-1,n.y,n.z,n.w};
    uint inv=n.x;
    #pragma unroll
    for(int i=0;i<5;i++)inv*=2-n.x*inv;
    uint4 a=one;
    for(int i=3;i>=0;i--){
        int k=(i==3||!w[3]&&(i==2||!w[2]&&(i==1||!w[1]))) ? 31-(int)clz(w[i]):31;
        for(;k>=0;k--){
            a=mont_square(a,n,0-inv);
            if((w[i]>>k)&1u)a=double_mod(a,n);
        }
    }
    flags[id]=(uchar)all(a==one);
}
