#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#define main stage_one_main
#include "five_uniform_polys.cpp"
#undef main
using M5=std::array<H,5>;
struct Group {std::array<int,5> which;};
std::vector<Group> cyc;
std::array<T,56> before;
std::array<H,56> values;
void prepare(const Form& f,const V&order,int residue,bool exact){
    int p=residue,acc=1,multi=0;V base{};
    for(int h=0;h<5;++h){if(exact){acc+=p%3;p/=3;}base[order[h]]=acc;if(acc>=2)multi|=1<<order[h];}
    for(int j=0;j<56;++j){int inc=0;for(int h=0;h<5;++h){inc+=pts[j][h]*(exact?3:1);int i=order[h];values[j][i]=base[i]+inc;}
        before[j]=f.bound(values[j],f.sink,exact?0:1,multi);
    }
}
bool groupcheck(int deg){
    std::array<T,56> y;
    for(auto &g:cyc){bool ok=true;
        for(int j=0;j<56;++j){std::array<T,3> a{};for(int i=0;i<5;++i)a[g.which[i]]+=values[j][i];
            T s=a[0]*a[1]*a[2];
            for(int i=0;i<3;++i)s+=a[i]*(a[i]-1)/2*a[(i+1)%3];
            y[j]=54*s-before[j];if(y[j]<0){ok=false;break;}
        }
        if(ok && coeffcheck(y,deg))return true;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=4)return 1;
    setup();
    for(int num=0;num<81;++num){Group g{};int code=num,mask=1;
        for(int i=1;i<5;++i){g.which[i]=code%3;mask|=1<<(code%3);code/=3;}
        if(mask==7)cyc.push_back(g);
    }
    std::ifstream inp(argv[1]);std::ofstream output(argv[2]);int t,m,p,r;long long closed=0,missed=0;
    bool exact=std::stoi(argv[3])!=0;
    while(inp>>t>>m>>p){r=0;if(exact)inp>>r;
        Form f(t,m);prepare(f,perms[p],r,exact);
        if(groupcheck(6))++closed;
        else {++missed;output<<t<<" "<<m<<" "<<p;if(exact)output<<" "<<r;output<<"\n";}
    }
    std::cout<<"cyclic comparison closed "<<closed<<" outstanding "<<missed<<"\n";
}
