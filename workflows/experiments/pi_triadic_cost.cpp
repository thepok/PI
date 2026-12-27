#include <algorithm>
#include <bitset>
#include <string>
#include <utility>
#include <stdexcept>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
struct Cost {int a,b,c,d;};
void check(bool b) { if(!b) throw runtime_error("cost check failed"); }
Cost edge(int d,int mask) {
    auto cost=[mask](int diff) {
        // The two impossible differences must never be used as bit indices.
        if (diff < -9 || diff > 9) return 1;
        return 1-((mask>>(9+diff))&1);
    };
    return {cost(d),cost(d+1),cost(d-10),cost(d-9)};
}
Cost product(Cost M,Cost L){
    return {min(M.a+L.a,M.b+L.c),min(M.a+L.b,M.b+L.d),
            min(M.c+L.a,M.d+L.c),min(M.c+L.b,M.d+L.d)};
}
int twice(const vector<int>& period, int mask) {
    Cost C[10];
    for (int d=0;d<10;++d) C[d]=edge(d,mask);
    Cost M={0,10000000,10000000,0};
    for (int d:period) M=product(M,C[d]);
    return min({2*M.a,2*M.d,M.b+M.c});
}
int triple_total(int mask) {
    int total=0;
    for(int t=0;t<1000;t++) {
        Cost C=product(product(edge(t/100,mask),edge((t/10)%10,mask)),edge(t%10,mask));
        total+=min({C.a,C.b,C.c,C.d});
    }
    return total;
}
bool branches(int a,int b,const vector<int>& P) {
    // Number of zero-cost labelled paths over one whole period,
    // capped at 2. The vertices at the period boundary are borrows.
    int W[2][2]={};
    for(int start=0;start<2;start++) {
        int f[2]={start==0,start==1};
        for(int d:P) {
            int g[2]={};
            for(int i=0;i<2;i++) for(int j=0;j<2;j++)
            for(int x=0;x<10;x++) if((a>>x)&1) {
                int y=x-d+10*i-j;
                if(y>=0 && y<10 && ((b>>y)&1)) g[j]+=f[i];
            }
            f[0]=min(2,g[0]);f[1]=min(2,g[1]);
        }
        W[start][0]=f[0]; W[start][1]=f[1];
    }
    return W[0][0]>1 || W[1][1]>1 ||
          (W[0][1] && W[1][0] && W[0][0]+W[0][1]+W[1][0]+W[1][1]>2);
}
string digits(int x) {
    string w;
    for(int i=0;i<10;i++) if(x&(1<<i)) w+=char('0'+i);
    return w;
}
int main() {
    check(edge(0, 0x7ffff).c == 1 && edge(9, 0x7ffff).b == 1);
    // Numerators 1, 2 and 4, with rows for denominators 3^4 through 3^9.
    const int minima[][3] = {{0,0,0}, {2,0,2}, {12,14,12}, {32,36,36},
                             {118,120,116}, {354,366,356}};
    const int counts[] = {54,84,104};
    int a=3,b=3;
    map<int,pair<int,int>> reps;
    for(int x=1;x<1024;x++) if(int(bitset<10>(x).count())==a)
    for(int y=1;y<1024;y++) if(int(bitset<10>(y).count())==b) {
        int D=0;
        for(int j=0;j<10;j++) if(y&(1<<j)) D|=x<<(9-j);
        reps.emplace(D,pair{x,y});
    }
    cout<<a<<" by "<<b<<", "<<reps.size()<<" differences\n";
    check(reps.size()==3599);
    int low=3000;
    for (auto row:reps) low=min(low,triple_total(row.first));
    cout<<"minimum total over 1000 triples "<<low<<endl;
    check(low==120);
    for(int q=81,row_id=0;q<=19683;q*=3,++row_id) {
        cout<<q;
        int col = 0;
        for(int r:{1,2,4}) {
            vector<int>P;
            int t=r;
            do { P.push_back(10*t/q);t=10*t%q; } while(t!=r);
            check((int)P.size()==q/9);
            int best=2*q,x=0,y=0;
            for(auto row:reps) {
                int z=twice(P,row.first);
                if(z<best) {
                    best=z; x=row.second.first;y=row.second.second;
                    if(best==0)break;
                }
            }
            cout<<" "<<best<<"/"<<2*P.size()<<"("<<digits(x)<<","<<digits(y)<<")";
            check(best==minima[row_id][col]);
            if(q>=729 || (q==243 && r!=2)) check(30*best>=2*(q/9));
            if(q<=243) {
                int branching=0;
                for(int i=1;i<1024;i++) if(bitset<10>(i).count()==3)
                for(int j=1;j<1024;j++) if(bitset<10>(j).count()==3)
                    branching+=branches(i,j,P);
                cout<<" branching="<<branching;
                check(branching == (q==243 ? 0 : counts[col]));
            }
            ++col;
        }
        cout<<endl;
    }
}
