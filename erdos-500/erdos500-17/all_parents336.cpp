#define DEGREE_EXTENSION_LIBRARY
#include "degree_extension61.cpp"
#include <string>

struct Parent {
    Solver engine;
    Degrees old{},surplus{};
    int oldedges=0;
    long long assignments=0, factors=0;
    bool any=false;
    Row certificate{};

    explicit Parent(const std::string& mask) {
        engine.limit=~0ULL;
        int k=0;
        for(int a=0;a<N;++a)for(int b=a+1;b<N;++b)for(int c=b+1;c<N;++c,++k){
            int loc=int(mask.size())-1-k/4;
            if(loc<0)continue;
            char ch=mask[loc];int value=ch<='9'?ch-'0':ch-'a'+10;
            if(!(value>>(k%4)&1))continue;
            ++oldedges;++old[a];++old[b];++old[c];
            for(auto t:{std::array<int,3>{a,b,c},{b,c,a},{c,a,b}}){
                int i=t[0],j=t[1],u=t[2];
                engine.through[i][j]|=1U<<u;engine.through[j][i]|=1U<<u;
                ++engine.codeg[i][j];++engine.codeg[j][i];
            }
        }
    }
    void check(int base){
        ++assignments;
        Degrees want{};
        Row allowed{};
        for(int i=0;i<N;++i){
            want[i]=base+surplus[i]-old[i];
            if(want[i]<0||want[i]>14)return;
            for(int j=0;j<i;++j){
                int margin=2*base+surplus[i]+surplus[j]-116-engine.codeg[i][j];
                if(margin<0)return;
                if(margin>0){allowed[i]|=1U<<j;allowed[j]|=1U<<i;}
            }
        }
        for(int i=0;i<N;++i)if(pop(allowed[i])<want[i])return;
        ++factors;
        Row adj{};
        if(engine.factor(all,allowed,want,adj)){any=true;certificate=adj;}
    }
    void distribute(int v,int left,unsigned high) {
        if(any)return;
        while(v<N && !(high>>v&1U))++v;
        if(v==N){if(left==0)check(62);return;}
        int initial=surplus[v];
        bool last=(high>>(v+1))==0;
        for(int add=last?left:0;add<=left;++add){
            if(62+initial+add-old[v]>14)break;
            surplus[v]=initial+add;
            distribute(v+1,left-add,high);
        }
        surplus[v]=initial;
    }
    void run(){
        if(oldedges==273){check(63);return;}
        if(oldedges!=274)return;
        Row conflict{};
        for(int i=0;i<N;++i)for(int j=0;j<N;++j)if(engine.codeg[i][j]>8)conflict[i]|=1U<<j;
        // Enumerate independently all possible vertices having full degree 62.
        // All other vertices have full degree at least 63.
        for(unsigned zero=0;zero<=all && !any;++zero){
            bool ok=true;
            for(unsigned it=zero;it;it&=it-1)if(zero&conflict[idx(it)]){ok=false;break;}
            if(!ok)continue;
            int left=16;
            for(int j=0;j<N;++j){
                if(zero>>j&1U){surplus[j]=0;continue;}
                surplus[j]=std::max(1,old[j]-62);
                for(unsigned it=zero;it;it&=it-1)
                    surplus[j]=std::max(surplus[j],engine.codeg[j][idx(it)]-8);
                left-=surplus[j];
            }
            if(left>=0)distribute(0,left,all^zero);
        }
    }
};

int main(int argc,char**argv){
    if(argc!=4)return 2;
    for(int i=0;i<=15;++i){bin[i][0]=bin[i][i]=1;for(int j=1;j<i;++j)bin[i][j]=bin[i-1][j-1]+bin[i-1][j];}
    int target=std::stoi(argv[2]);
    std::ifstream fp(argv[1]);std::ofstream out(argv[3]);
    if(!fp||!out||(target!=273&&target!=274))return 2;
    long long parents=0,fas=0,nums=0,nodes=0;
    auto start=std::chrono::steady_clock::now();
    std::string mask;
    while(fp>>mask){
        Parent p(mask);
        if(p.oldedges!=target)continue;
        p.run();
        ++parents;
        out<<mask<<" "<<p.assignments<<" "<<p.factors<<" "<<p.engine.nodes<<" "<<p.any<<"\n";
        if(p.any){
            std::cout<<"WITNESS "<<mask<<" link";
            for(unsigned row:p.certificate)std::cout<<" "<<row;
            std::cout<<std::endl;
            return 0;
        }
        fas+=p.factors;nums+=p.assignments;nodes+=p.engine.nodes;
        if(parents%(target==273?2000:20)==0){
            out.flush();
            std::cout<<target<<" parents="<<parents<<" nodes="<<nodes<<std::endl;
        }
    }
    std::cout<<"COMPLETE "<<target<<" parents="<<parents<<" degree_vectors="<<nums
        <<" viable="<<fas<<" nodes="<<nodes<<" seconds="
        <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
}
