#define main enumerate13_entry
#include "enumerate13.cpp"
#undef main
#include <random>
int main(){
    std::mt19937 rng(1047603);Templates templ(4);int tested=0,with_spare=0,rejected=0;Bits T=(1u<<13)|(1u<<14)|(1u<<15)|(1u<<16);
    std::vector<Triple> triangles;for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int k=j+1;k<17;k++)triangles.push_back({i,j,k});
    for(int trial=0;trial<160;trial++){
        std::array<int,136> L{},m{};std::vector<int> common,other,red,blue;
        for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)(j<13?common:other).push_back(templ.pi[i][j]);
        std::shuffle(common.begin(),common.end(),rng);
        for(size_t i=0;i<common.size();i++)(i<39?red:blue).push_back(common[i]);
        for(auto dst:{&red,&blue}){std::shuffle(other.begin(),other.end(),rng);dst->insert(dst->end(),other.begin(),other.begin()+39);}
        for(int p:red)L[p]|=1;for(int p:blue)L[p]|=2;for(int i=0;i<136;i++)m[i]=std::popcount((unsigned)L[i]);
        Seed b;
        for(auto [i,j,k]:triangles){auto a=templ.pi[i][j],v=templ.pi[i][k],z=templ.pi[j][k];
            if(L[a]&L[v]&L[z])continue;
            // The old graph is a random subgraph of cyclic three-part Turan.
            int c[3]{};++c[i%3];++c[j%3];++c[k%3];
            bool include=c[0]==1&&c[1]==1;for(int x=0;x<3;x++)include|=c[x]==2&&c[(x+1)%3]==1;
            if(!include||rng()%5==0)continue;
            for(auto [x,y,z]:{Triple{i,j,k},Triple{j,i,k},Triple{k,i,j}}){
                b.links[x][y]|=1u<<z;b.links[x][z]|=1u<<y;++b.degree[x];
            }
        }
        Fast f(b,T,templ,1000000);f.witness_path="NUL";auto q=m;
        if(!f.colorable(q,0))return 2;++tested;
        int extra=0;for(int v:other){
            if(m[v]>=2)continue;++m[v];bool ok=true;
            for(auto [i,j,k]:f.hyp)if(m[i]+m[j]+m[k]>4){ok=false;break;}
            if(ok)++extra;else --m[v];if(extra==2)break;
        }
        if(extra&&!f.colorable(m,extra))return 3;if(extra)++with_spare;
    }
    for(int trial=0;trial<40;trial++){
        Seed b;std::array<int,136> m{};std::vector<int> avail;int special[3]={13,14,15};
        for(int i:special)m[templ.pi[0][i]]=1;
        for(int a=0;a<3;a++)for(int c=a+1;c<3;c++){
            int i=special[a],j=special[c];m[templ.pi[i][j]]=2;
            for(auto [x,y,z]:{Triple{0,i,j},Triple{i,0,j},Triple{j,0,i}}){b.links[x][y]|=1u<<z;b.links[x][z]|=1u<<y;++b.degree[x];}
        }
        for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)if(!m[templ.pi[i][j]]){avail.push_back(templ.pi[i][j]);if(j>=13)avail.push_back(templ.pi[i][j]);}
        std::shuffle(avail.begin(),avail.end(),rng);for(int j=0;j<147;j++)++m[avail[j]];
        Fast f(b,T,templ,1000000);f.witness_path="NUL";
        if(f.colorable(m,0))return 4;++rejected;
    }
    std::cout<<"known feasible: "<<tested<<"; feasible after optional deletions: "<<with_spare<<"; parity-obstructed: "<<rejected<<"\n";
}
