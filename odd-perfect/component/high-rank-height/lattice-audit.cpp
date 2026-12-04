#define main height_cli
#include "radical-lattice.cpp"
#undef main

int main(){
    U excluded=0,solved=0;
    for(U M=2;M<=300;++M){
        for(U a=1;a<M;a+=2){
            for(U cap=1;cap<=M;cap+=3){
                for(unsigned top:{1u,3u,5u,11u}){
                    auto res=solve<U,std::int64_t>(a,M,cap,top);
                    auto alt=solve<W,__int128>(a,M,cap,top);
                    if(res.g!=alt.g||res.inv!=alt.inv)std::abort();
                    if(!res.g){
                        for(U z=1;z<=cap;++z){
                            U rem=(a*z)%M;
                            if(rem<=top||M-rem<=top)std::abort();
                        }
                        ++excluded;
                    }else{
                        if(res.g!=std::gcd(a,M)|| (a/res.g*res.inv)%(M/res.g)!=1%(M/res.g))std::abort();
                        ++solved;
                    }
                }
            }
        }
    }
    std::cout<<"EUCLID "<<excluded<<" "<<solved<<"\n";
    k=6; chosen[0]=3;chosen[1]=5;chosen[2]=17;chosen[3]=257;primes={263};
    W A=65535,F=65536;X=1200000000000000;hits=0;
    products(4,0,A,F,1,X/A,1u<<3);
    if(hits!=1)std::abort();
    std::cout<<"POSITIVE CONTROL PASS\n";
    return 0;
}
