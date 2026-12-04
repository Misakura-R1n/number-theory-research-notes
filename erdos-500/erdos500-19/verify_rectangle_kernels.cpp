// Independent positive-orbit count and face-by-face verifier for bounded-side kernels.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
void require(bool x){if(!x)throw runtime_error("certificate mismatch");}
struct Verifier{
    int a,l,last;vector<int> type,degree,hist;
    vector<vector<int>> maps,perms;
    uint64_t total=0,weight=0,records=0,circuits=0;
    Verifier(int n,int h):a(n),l(h),last((1<<n)-1),degree(n),hist(n+1){
        vector<int> p(a);iota(p.begin(),p.end(),0);do{
            bool ok=true;for(int i=0;i<l;i++)ok&=p[i]<l;
            if(!ok)continue;perms.push_back(p);vector<int> repr(1<<a);
            for(int i=1;i<=last;i++)for(int k=0;k<a;k++)if(i>>k&1)repr[i]|=1<<p[k];
            maps.push_back(repr);
        }while(next_permutation(p.begin(),p.end()));
        // A column is present exactly when it uses at least one low-degree row.
        for(int i=last;i>0;i--)if(i&((1<<l)-1))type.push_back(i);
    }
    int gap()const{
        int sum=0;
        for(int t=1;t<a;t++){
          int z=t*t;for(int r:degree)z-=max(0,t-r);
          for(int d=0;d<t;d++)z-=hist[d]*(t-d);
          sum+=max(0,z);
        }
        return sum;
    }
    void count(int i,int width){
        if(i==int(type.size())){
            if(width<=a)return;
            for(int j=l;j<a;j++)if(degree[j]<a)return;
            total+=gap()>0;return;
        }
        int b=type[i],k=0,d=a-popcount(unsigned(b));
        for(;;){
            count(i+1,width+k);
            bool add=true;for(int j=0;j<l;j++)if((b>>j&1)&&degree[j]==a-1)add=false;
            if(!add)break;
            for(int j=0;j<a;j++)degree[j]+=b>>j&1;hist[d]++;k++;
        }
        for(int j=0;j<a;j++)degree[j]-=k*(b>>j&1);hist[d]-=k;
    }
    void replay(string path){
        ifstream in(path);require(in.good());
        string s,code;int target;
        unordered_set<string> unique;
        while(in>>s>>target>>code){
            require(int(s.size())==last&&unique.insert(s).second);
            vector<int> m{0},cols;
            fill(degree.begin(),degree.end(),0);fill(hist.begin(),hist.end(),0);
            for(int b=1;b<=last;b++){
                int k=s[b-1]-'0';require(k>=0&&k<a);m.push_back(k);
                require(!k||(b&((1<<l)-1)));for(int j=0;j<a;j++)degree[j]+=k*(b>>j&1);
                hist[a-popcount(unsigned(b))]+=k;for(int i=0;i<k;i++)cols.push_back(b);
            }
            require(int(cols.size())>a);for(int i=0;i<a;i++)require((degree[i]<a)==(i<l));
            for(int i=1;i<a;i++)if(i!=l)require(degree[i]>=degree[i-1]);
            require(target>0&&gap()==target&&int(code.size())==4*target);
            set<uint32_t> fs;
            for(int i=0;i<4*target;i+=4){
                int r=code[i]-'A',q=code[i+1]-'A',j=code[i+2]-'A',k=code[i+3]-'A';
                require(0<=r&&r<q&&q<a&&0<=j&&j<int(cols.size())&&0<=k&&k<int(cols.size())&&j!=k);
                require((cols[j]>>r&1)&&!(cols[j]>>q&1)&&!(cols[k]>>r&1)&&(cols[k]>>q&1));
                uint32_t mask=(1u<<r)|(1u<<q)|(1u<<(a+j))|(1u<<(a+k));
                for(int v:{r,q,a+j,a+k})require(fs.insert(mask^(1u<<v)).second);
            }
            int aut=0;
            for(size_t g=0;g<maps.size();g++){
                bool samed=true;for(int i=0;i<a;i++)samed&=degree[i]==degree[perms[g][i]];
                if(!samed)continue;
                int first=1;while(first<=last&&m[first]==m[maps[g][first]])first++;
                if(first>last)aut++;else require(m[first]<m[maps[g][first]]);
            }
            require(aut>0&&maps.size()%aut==0);
            weight+=maps.size()/aut;records++;circuits+=target;
        }
        require(in.eof() && weight==total);
        cout<<a<<" "<<l<<" VERIFIED positive labeled "<<total<<" orbits "<<records<<" circuits "<<circuits<<endl;
    }
};
int main(int argc,char**argv){if(argc!=4)return 1;int a=stoi(argv[1]),l=stoi(argv[2]);Verifier v(a,l);v.count(0,0);v.replay(string(argv[3])+"/"+to_string(a)+"-"+to_string(l)+".txt");}
