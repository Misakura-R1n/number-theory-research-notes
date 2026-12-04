#include <algorithm>
#include <chrono>
#include <climits>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
struct Mod {int m,d,r,tabu; bool fixed;};
bool prime(int n){if(n<2)return false;for(int j=2;j*j<=n;j++)if(n%j==0)return false;return true;}
int main(int argc,char**argv){
 if(argc<6){cerr<<"period base steps seed output [banned...]\n";return 1;}
 int L=stoi(argv[1]),base=stoi(argv[2]),steps=stoi(argv[3]); mt19937 rng(stoul(argv[4]));
 set<int>banned;for(int i=6;i<argc;i++)banned.insert(stoi(argv[i]));
 vector<Mod> mods;vector<int>fixed;
 for(int d=2;d<=L;d++)if(L%d==0)for(int m:set<int>{d,(base?base:1)*d}){
   if(base==0){if(m<4||banned.count(m)||!prime(m+1))continue;}
   else if(m==base||m/gcd(m,base)!=d||banned.count(m)||!prime(2*m+1))continue;
   bool f=all_of(fixed.begin(),fixed.end(),[&](int t){return gcd(t,d)==1;});
   if(f)fixed.push_back(d);
   mods.push_back({m,d,0,0,f});
 }
 vector<int> cnt(L),w(L),who(L),holes;int global=L;
 vector<int> xo(L),br(mods.size());
 vector<vector<int>> gain;for(auto z:mods)gain.emplace_back(z.d,0);
 const char *seed_file=getenv("COVER273_SEED");vector<int> seed(mods.size(),-1);
 if(seed_file){ifstream in(seed_file);string line;getline(in,line);int m,r;
  while(in>>m>>r)for(int j=0;j<(int)mods.size();j++)if(m==mods[j].m){
   if(base<=1)seed[j]=r;
   else for(int t=0;t<mods[j].d;t++)if((2*t+1)%m==r){seed[j]=t;break;}
  }
 }
 for(int restart=0;restart<12&&global>0;restart++){
  fill(cnt.begin(),cnt.end(),0);fill(w.begin(),w.end(),1);fill(xo.begin(),xo.end(),0);
  fill(br.begin(),br.end(),0);for(auto& v:gain)fill(v.begin(),v.end(),0);
  for(int j=0;j<(int)mods.size();j++){auto& z=mods[j];z.tabu=-1;
   if(seed_file&&seed[j]>=0&&restart%4!=3){z.r=seed[j];}
   else if(z.fixed)z.r=0;
   else if(restart%4!=2){
    vector<int> scores(z.d);int high=-1,rr=0;
    for(int x=0;x<L;x++)if(!cnt[x])scores[x%z.d]++;
    for(int i=0;i<z.d;i++){int sc=scores[i]*64+rng()%64;if(sc>high){high=sc;rr=i;}}
    z.r=rr;
   }else z.r=rng()%z.d;
   for(int x=z.r;x<L;x+=z.d){cnt[x]++;xo[x]^=j;}
  }
  holes.clear();for(int x=0;x<L;x++)if(!cnt[x]){who[x]=holes.size();holes.push_back(x);}
  for(int x:holes)for(int j=0;j<(int)mods.size();j++)gain[j][x%mods[j].d]++;
  for(int x=0;x<L;x++)if(cnt[x]==1)br[xo[x]]++;
  int best=L,stuck=0;
  for(int it=0;it<steps;it++){
   int h=holes.size();
   if(h<global){
    global=h;ofstream out(argv[5]);out<<L<<' '<<base<<' '<<global<<'\n';
    if(base==2)out<<2<<' '<<0<<'\n';
    for(auto z:mods)out<<z.m<<' '<<((base?base:1)*z.r+(base==2))%z.m<<'\n';
    if(!h)break;
   }
   if(h<best){best=h;stuck=0;}else stuck++;
   if(stuck>0&&stuck%47==0)for(int x:holes){w[x]++;for(int j=0;j<(int)mods.size();j++)gain[j][x%mods[j].d]++;}
   if(it%5000==4999){
    for(auto& v:gain)fill(v.begin(),v.end(),0);fill(br.begin(),br.end(),0);
    for(auto& v:w)v=1+v/2;
    for(int x=0;x<L;x++)if(cnt[x]==1)br[xo[x]]+=w[x];
    for(int x:holes)for(int j=0;j<(int)mods.size();j++)gain[j][x%mods[j].d]+=w[x];
   }
   int x=holes[rng()%h], winner=-1,target=-1,score=INT_MIN;
   bool noise=(rng()%100<5);
   for(int j=0;j<(int)mods.size();j++){
    auto z=mods[j];int rr=x%z.d;if(z.fixed||rr==z.r)continue;
    int val=gain[j][rr]-br[j];
    val=val*16+(rng()%16);
    if(z.tabu>it)val-=20000;
    if(noise)val+=(rng()%65);
    if(val>score){score=val;winner=j;target=rr;}
   }
   if(winner<0)break;
   auto& z=mods[winner];
   for(int k=z.r;k<L;k+=z.d){
    xo[k]^=winner; --cnt[k];
    if(cnt[k]==0){br[winner]-=w[k];who[k]=holes.size();holes.push_back(k);
       for(int j=0;j<(int)mods.size();j++)gain[j][k%mods[j].d]+=w[k];
    }else if(cnt[k]==1)br[xo[k]]+=w[k];
   }
   for(int k=target;k<L;k+=z.d){
    if(cnt[k]==0){br[winner]+=w[k];int i=who[k];who[holes.back()]=i;holes[i]=holes.back();holes.pop_back();
       for(int j=0;j<(int)mods.size();j++)gain[j][k%mods[j].d]-=w[k];
    }else if(cnt[k]==1)br[xo[k]]-=w[k];
    ++cnt[k];xo[k]^=winner;
   }
   z.r=target;z.tabu=it+1+rng()%6;
  }
 }
 cout<<L<<" base "<<base<<" best_holes "<<global<<" mods "<<mods.size()<<"\n";
}
