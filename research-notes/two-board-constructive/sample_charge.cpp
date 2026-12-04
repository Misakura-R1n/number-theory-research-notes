#include <array>
#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
#include <string>
using namespace std;
struct Point { double x,y; int weight; vector<pair<int,int>> effects; };
struct Feature { int mask=0,w; string table; };
struct Pose { int x=0,y=0,t=0; long long cost=20000000000LL; };
const double L=4.613, A=4.613/4.661, Q=1e8;
vector<Point> pts;vector<Feature> feats;vector<int> cells[48][48];
long long fee(int x0,int y0,int t0){
 double x=x0/Q,y=y0/Q,t=t0/1e6,c=(1-t*t)/(1+t*t),s=2*t/(1+t*t),r=(c+s)*A/2;
 if(x<r||y<r||x>L-r||y>L-r||t<0||t>0.41421356)return 20000000000LL;
 long long charge=0;vector<int> touched;
 for(int i=int((x-r)*10);i<=int((x+r)*10);++i)
 for(int j=int((y-r)*10);j<=int((y+r)*10);++j)
 for(int k:cells[i][j]){
    auto&p=pts[k];double u=p.x-x,v=p.y-y;
    if(abs(c*u+s*v)>A/2||abs(c*v-s*u)>A/2)continue;
    charge+=p.weight;
    for(auto [k,flag]:p.effects){if(!feats[k].mask)touched.push_back(k);feats[k].mask |=flag;}
 }
 for(int i:touched){auto&f=feats[i];if(f.table[f.mask]=='1')charge+=f.w;f.mask=0;}
 return charge;
}
int main(int argc,char**argv){
    ifstream f("charge.dat");int n,m;f>>n>>m;pts.resize(n);feats.resize(m);
    for(int i=0;i<n;++i){long long x,y;f>>x>>y>>pts[i].weight;pts[i].x=x/1e10;pts[i].y=y/1e10;cells[x/1000000000LL][y/1000000000LL].push_back(i);}
    for(int i=0;i<m;++i){int sz;f>>sz>>feats[i].w;for(int j=0;j<sz;++j){int p;f>>p;pts[p].effects.push_back({i,1<<j});}f>>feats[i].table;}
    mt19937_64 rng(8679132);uniform_real_distribution<double> U(0,1);normal_distribution<double> Z(0,1);
    int trials=argc>1?stoi(argv[1]):140000;
    for(int special=0;special<=1;++special){
      vector<Pose> elite;Pose best;
      for(int i=0;i<trials;++i){
        Pose p;
        if(elite.size()<32 || U(rng)<.30){
            p.t=round(U(rng)*414213);double t=p.t/1e6,c=(1-t*t)/(1+t*t),s=2*t/(1+t*t),r=A*(c+s)/2;
            double cap=special?A:L/2;p.x=ceil(Q*(r+U(rng)*(cap-r)));p.y=ceil(Q*(r+U(rng)*(L-r*2)));
        }else{
            p=elite[rng()%elite.size()];double step=pow(10,-1-4*U(rng));
            p.x+=round(Q*step*Z(rng));p.y+=round(Q*step*Z(rng));p.t+=round(1e6*step*Z(rng));
        }
        double t=p.t/1e6;
        if(special && ((1-t*t+2*t)/(1+t*t)<=1.09||p.x/Q>A))continue;
        p.cost=fee(p.x,p.y,p.t);
        if(p.cost>=20000000000LL)continue;
        if(p.cost<best.cost){best=p;cout<<special<<" "<<i<<" "<<p.cost<<" "<<p.x<<" "<<p.y<<" "<<p.t<<"\n"<<flush;}
        if(elite.size()<32){elite.push_back(p);continue;}
        auto nearest=min_element(elite.begin(),elite.end(),[&](auto&a,auto&b){
          auto distance=[&](auto&v){return hypot((v.x-p.x)/Q,(v.y-p.y)/Q)+abs(v.t-p.t)/1e6;};
          return distance(a)<distance(b);
        });
        if(hypot((nearest->x-p.x)/Q,(nearest->y-p.y)/Q)+abs(nearest->t-p.t)/1e6<.04){
            if(p.cost<nearest->cost)*nearest=p;
        }else{
            auto worst=max_element(elite.begin(),elite.end(),[](auto&a,auto&b){return a.cost<b.cost;});
            if(p.cost<worst->cost)*worst=p;
        }
      }
    }
}
