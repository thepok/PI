// Exact integer enumeration for the decimal pair bound.
// Build with g++ -std=c++20 -O3 pi_fifteen_pairs.cpp
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using I = uint64_t;
using Rows = array<unsigned,10>;
unsigned n;
Rows degree, A, digit;
vector<unsigned> row[11];
I profiles_kept, graphs_tested, graphs_kept;
array<I,5> counts;

// Test max(A^26 1) >= 10^13. Every entry at every stage is
// bounded by sqrt(10)*14^13 via the Frobenius norm.
bool large(const Rows& a) {
    array<I,10> v{}, w{};
    fill_n(v.begin(),n,1);
    for(int r=0;r<26;r++){
        for(unsigned i=0;i<n;i++){
            w[i]=0;
            for(unsigned q=a[i];q;q&=q-1) w[i]+=v[countr_zero(q)];
        }
        v=w;
    }
    return *max_element(v.begin(),v.begin()+n)>=10000000000000ULL;
}

// List path prefixes and check their residue differences modulo 10^r.
// A zero return is a counterexample to the finite exclusion test.
int first_hole(){
    struct Prefix { int value; unsigned last; };
    static vector<Prefix> p,q;
    static bool seen[10000];
    p.clear();
    for(unsigned i=0;i<n;i++)p.push_back({int(digit[i]),i});
    int M=10;
    for(int r=1;r<=4;r++,M*=10){
        fill_n(seen,M,false);
        for(auto x:p)for(auto y:p){
            int d=x.value-y.value;
            seen[d<0?d+M:d]=true;
        }
        for(int k=0;k<M-1;k++)if(!seen[k]&&!seen[k+1])return r;
        // The last cyclic adjacency includes residue 0, always present.
        if(r==4)return 0;
        q.clear();
        for(auto x:p)for(unsigned t=A[x.last];t;t&=t-1){
            unsigned y=countr_zero(t);
            q.push_back({10*x.value+int(digit[y]),y});
        }
        p.swap(q);
    }
    return 0;
}

void assignments(unsigned ix,unsigned used){
    if(ix<n){
        unsigned lo=ix && degree[ix]==degree[ix-1]? digit[ix-1]+1:0;
        for(unsigned v=lo;v<10;v++) if(!(used>>v&1)){
            digit[ix]=v;
            assignments(ix+1,used|(1u<<v));
        }
    } else if(used&1) counts[first_hole()]++;
}

void graphs(unsigned ix,unsigned used){
    if(ix<n){
        for(unsigned r:row[degree[ix]]){
            A[ix]=r;
            graphs(ix+1,used|r);
        }
        return;
    }
    graphs_tested++;
    if(used+1!=(1u<<n)||!large(A))return;
    graphs_kept++;
    assignments(0,0);
}

void profiles(unsigned ix,unsigned high,unsigned remain){
    if(ix<n){
        for(unsigned r=1;r<=high && r<=remain;r++){
            degree[ix]=r;
            profiles(ix+1,r,remain-r);
        }
        return;
    }
    if(remain!=0)return;
    for(unsigned i=0;i<n;i++) A[i]=(1u<<degree[i])-1;
    if(!large(A))return;
    profiles_kept++;
    graphs(0,0);
}

int main(){
    cout<<"digits profiles matrices retained hole1 hole2 hole3 hole4 survivors"<<endl;
    for(n=4;n<=10;n++){
        profiles_kept=graphs_tested=graphs_kept=0;
        counts.fill(0);
        for(auto& R:row)R.clear();
        for(unsigned r=1;r<(1u<<n);r++)row[popcount(r)].push_back(r);
        profiles(0,n,14);
        cout<<n<<" "<<profiles_kept<<" "<<graphs_tested<<" "<<graphs_kept;
        for(int k=1;k<=4;k++)cout<<" "<<counts[k];
        cout<<" "<<counts[0]<<endl;
        if(counts[0])return 1;
    }
}
