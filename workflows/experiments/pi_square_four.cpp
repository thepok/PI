/* Compile with g++ -std=c++17 -O3 -UNDEBUG. Supply floor(10^240 pi)
   as the only input. Use C from pi_square_decoder.py. */
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>

using I = long long;
constexpr int L = 150;
constexpr I M = 10000000000LL;
I pihead[L+1], theta[L+1], phase[L+1], lo, hi;
I visited = 0;
int h, d, parity, deepest;

// Positions with all distinct unordered sums of two different members.
struct Pattern {
    int w[L+1]{}, n = 0;
    bool sums[2*L+1]{};
    bool push(int t, int forbidden_gap) {
        if (n && t - w[n-1] == forbidden_gap) return false;
        for (int i=0; i<n; ++i) if (sums[w[i]+t]) return false;
        for (int i=0; i<n; ++i) sums[w[i]+t] = true;
        w[n++] = t;
        return true;
    }
    void pop() {
        int t = w[--n];
        for (int i=0; i<n; ++i) sums[w[i]+t] = false;
    }
} input, diagonal;

// Recompute fractional part, retaining a small error uniformly in depth.
I fraction(int i) {
    I q = phase[i];
    for (int j=0; j<input.n; ++j) q -= theta[i-input.w[j]];
    return (q%M+M)%M;
}

void visit(int i, I m, I f, int last_bit) {
    ++visited;
    assert(i <= L);
    deepest = std::max(deepest, i);
    for (int u=0; u<=1; ++u) {
        if (u && !input.push(i,1)) continue;
        I g = fraction(i);
        I delta = 10*f - u*theta[0] - g;
        I nearest = (delta + 100*M + M/2)/M - 100;
        I a = 10*m + nearest;
        for (int v=0; v<=(d!=0 && !last_bit); ++v) {
            for (int b=0; b<=(i%2 == parity); ++b) {
                if (b && !diagonal.push(i,2)) continue;
                for (int r=0; r<=3; ++r) {
                    I next = a + d*v - h*h*(2*r+b);
                    if (lo <= M*next+g && M*next+g <= hi)
                        visit(i+1, next, g, v);
                }
                if (b) diagonal.pop();
            }
        }
        if (u) input.pop();
    }
}

void checks(bool periodic) {
    visited = 0;
    const int modulus = periodic ? 2997 : 81;
    int calls = 0;
    for (h=-9; h<=9; ++h) if (h) {
        deepest = 0;
        for (int i=0; i<=L; ++i) {
            theta[i] = 2*h*pihead[i];
            if (i) theta[i] %= M;
        }
        for (d=-9; d<=9; ++d) if (periodic == (d==0)) {
            lo = (std::min(theta[0],0LL) - M*std::max(0,d))*10/99 - M/1000;
            hi = (std::max(theta[0],0LL) - M*std::min(0,d))*10/99
                 + M*h*h*6/9 + M*h*h*1000/9999 + M/1000;
            for (int t=0; t<modulus; ++t) if (periodic || t%9==0 || t%3==2) {
                int q = t;
                for (int i=0; i<=L; ++i) {
                    phase[i] = q*M/modulus;
                    q = (10*q)%modulus;
                }
                for (parity=0; parity<=1; ++parity) {
                    ++calls;
                    assert(input.push(0,1));
                    I f = fraction(0);
                    for (I m=lo/M-1; m<=hi/M; ++m)
                        if (lo<=M*m+f && M*m+f<=hi) visit(1,m,f,0);
                    input.pop();
                }
            }
        }
        std::cout << h << " " << deepest << std::endl;
    }
    std::cout << calls << " " << visited << std::endl;
}

int main() {
#ifdef NDEBUG
    return 2;
#endif
    std::string s;
    std::cin >> s;
    assert(s.size()==241 && s[0]=='3');
    pihead[0] = std::stoll(s.substr(0,11));
    for (int i=1; i<=L; ++i) pihead[i] = std::stoll(s.substr(i+1,10));
    checks(true);
    checks(false);
}
