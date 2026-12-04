// Finite kernels for every width with a fixed number of rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct Rect {array<int,4> face,point;};
struct Search {
    int a,L,sz,w=0;
    array<int,6> deg{};array<int,64> cnt{};vector<int> choices,cols;
    vector<array<int,6>> perms;vector<array<int,64>> ren;
    uint64_t raw=0,kept=0,pos=0,failed=0,printed=0;ofstream out,miss;
    mt19937 rng{20261205};
    Search(int n,int l,string dir):a(n),L(l),sz(1<<a),out(dir+"/"+to_string(n)+"-"+to_string(l)+".txt"),miss(dir+"/"+to_string(n)+"-"+to_string(l)+".missing"){
        for(int c=1;c<sz;c++)if(c&((1<<L)-1))choices.push_back(c);
        array<int,6> pm{};iota(pm.begin(),pm.end(),0);
        do{
          bool fit=true;for(int i=0;i<L;i++)if(pm[i]>=L)fit=false;
          if(fit){perms.push_back(pm);array<int,64> rr{};for(int i=1;i<sz;i++)rr[i]=rr[i&(i-1)]|(1<<pm[countr_zero(unsigned(i))]);ren.push_back(rr);}
        }while(next_permutation(pm.begin(),pm.begin()+a));
    }
    bool canonical() {
        for(int i=1;i<a;i++)if(i!=L && deg[i-1]>deg[i])return false;
        for(size_t j=1;j<perms.size();j++){
            bool eq=true;for(int i=0;i<a;i++)if(deg[i]!=deg[perms[j][i]])eq=false;
            if(!eq)continue;
            for(int i=1;i<sz;i++)if(cnt[i]!=cnt[ren[j][i]]){
                if(cnt[i]>cnt[ren[j][i]])return false;break;
            }
        }
        return true;
    }
    string signature(){string s;for(int i=1;i<sz;i++)s+=char('0'+cnt[i]);return s;}
    static int tri(int x,int y){if(x>y)swap(x,y);return y*(y-1)/2+x;}
    vector<int> packing(const vector<Rect>&rs,int need,int nf) {
        vector<int>freq(nf),id(rs.size()),res;
        for(auto&r:rs)for(int f:r.face)freq[f]++;
        iota(id.begin(),id.end(),0);vector<int>score(rs.size());
        for(int tr=0;tr<48;tr++){
            for(size_t i=0;i<rs.size();i++){
                int sc=0;for(int f:rs[i].face)sc+=freq[f];
                score[i]=tr==0?sc*200:tr==1?int(rng()%2000):sc*int(tr<10?170:35)+int(rng()%1300);
            }
            sort(id.begin(),id.end(),[&](int x,int y){return pair(score[x],x)<pair(score[y],y);});
            vector<char> used(nf);res.clear();
            for(int i:id){bool good=true;for(int f:rs[i].face)if(used[f])good=false;
                if(!good)continue;for(int f:rs[i].face)used[f]=1;res.push_back(i);if(int(res.size())==need)return res;}
        }
        return {};
    }
    void visit(){
        if(w<=a)return;for(int i=L;i<a;i++)if(deg[i]<a)return;
        raw++;if(!canonical())return;kept++;
        int gap=0;
        for(int t=1;t<a;t++){int h=t*t;for(int i=0;i<a;i++)h-=max(0,t-deg[i]);
            for(int c:choices)if(cnt[c])h-=cnt[c]*max(0,t-a+popcount(unsigned(c)));gap+=max(0,h);}
        if(!gap)return;pos++;
        cols.clear();for(int c:choices)for(int cc=0;cc<cnt[c];cc++)cols.push_back(c);
        vector<Rect> rs;int off=a*(a-1)/2*w,nf=off+w*(w-1)/2*a;
        for(int i=0;i<a;i++)for(int k=i+1;k<a;k++)for(int j=0;j<w;j++)if((cols[j]>>i&1)&&!(cols[j]>>k&1))
         for(int l=0;l<w;l++)if((cols[l]>>k&1)&&!(cols[l]>>i&1)){
            rs.push_back({{tri(i,k)*w+j,tri(i,k)*w+l,off+tri(j,l)*a+i,off+tri(j,l)*a+k},{i,k,j,l}});
         }
        auto res=packing(rs,gap,nf);string sig=signature();
        if(res.empty()){failed++;miss<<sig<<" "<<gap<<"\n";return;}
        out<<sig<<" "<<gap<<" ";for(int i:res)for(int v:rs[i].point)out<<char('A'+v);out<<"\n";printed+=res.size();
    }
    void rec(size_t j){
        if(j==choices.size()){visit();return;}
        int c=choices[j],mx=a-1;for(int i=0;i<L;i++)if(c>>i&1)mx=min(mx,a-1-deg[i]);
        for(int h=0;h<=mx;h++){
            cnt[c]=h;rec(j+1);
            if(h<mx){w++;for(int i=0;i<a;i++)if(c>>i&1)deg[i]++;}
        }
        cnt[c]=0;w-=mx;for(int i=0;i<a;i++)if(c>>i&1)deg[i]-=mx;
    }
    void run(){rec(0);cout<<a<<" "<<L<<" labeled "<<raw<<" types "<<kept<<" positive "<<pos<<" cycles "<<printed<<" open "<<failed<<endl;}
};
int main(int argc,char**argv){if(argc!=4)return 1;int a=atoi(argv[1]),l=atoi(argv[2]);if(a<2||a>6||l<1||l>a)return 1;Search(a,l,argv[3]).run();}
