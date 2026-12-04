uint rem32(const uint x,const uint p,const uint recip) {
    uint r=x-mul_hi(x,recip)*p;
    return r>=p?r-p:r;
}
__kernel void coarse(__global const uint4* dense,__global const uint* masks,uint num,uint badlast,uint baseword,uint words,uint limits,
                     __global uint* counter,__global uint* out) {
    uint localword=get_global_id(0);
    if(localword>=words)return;
    uint w=baseword+localword;
    uint mask=~0u;
    for(uint j=0;j<num && mask;j++){
        uint4 e=dense[j];
        mask &= masks[e.z+rem32(w,e.x,e.y)];
    }
    if(localword+1==words)mask &= badlast;
    while(mask){
        uint b=31-clz(mask&(-mask));mask&=mask-1;
        uint i=atomic_inc(counter);
        if(i<limits)out[i]=(localword<<5)+b;
    }
}
__kernel void fine(__global const uint4* primes,__global const uint* plusbase,uint num,uint wanted,uint batchno,
                   __global const uint* ids,uint count,__global uint* counter,__global uint* out) {
    uint idx=get_global_id(0);if(idx>=count)return;
    uint x=ids[idx];
    for(uint j=0;j<num;j++) {
        uint4 e=primes[j];
        uint b=rem32(e.z*rem32(x,e.x,e.y),e.x,e.y);
        uint v=b+plusbase[j]+rem32(e.w*batchno,e.x,e.y);
        if(v>=e.x)v-=e.x;if(v>=e.x)v-=e.x;
        if(v<=24 && ((wanted>>v)&1u))return;
    }
    out[atomic_inc(counter)]=x;
}
