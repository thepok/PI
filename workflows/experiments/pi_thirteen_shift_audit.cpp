/*
Thirteen and twelve positive decimal shifts. Label — experiment.
C++17. Example: g++ -std=c++17 -O3 pi_thirteen_shift_audit.cpp -o thirteen
Compile a second time with -DTERMS=12 to audit the twelve-term classification.
No inputs. Uses about 390 MB. All interval endpoints are integers after scaling.
*/
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

#ifndef TERMS
#define TERMS 13
#endif
constexpr int Q = TERMS;
static_assert(Q == 12 || Q == 13);

using I = std::int64_t;
constexpr int P = 100000000;
constexpr I N = 100 * I(P);
constexpr int power[] = {1, 10, 100, 1000, 10000, 100000, 1000000, 10000000};
std::vector<std::uint16_t> distance_to_allowed[11];

void check(bool ok) {
    if (!ok) throw std::runtime_error("Unexpected result");
}

// Mark every eight-digit open cell hit by a scaled legal prefix hull.
void mark(int k, int v) {
    if (k < 8) {
        for (int d = 0; d + v % 10 <= 9; ++d) mark(k+1, 10*v+d);
        return;
    }
    auto& a = distance_to_allowed[1];
    for (int h = 1; h <= 9; ++h) {
        for (int r = 0; 11*r < h*(10-v%10); ++r) {
            int u = (h*v+r) % P;
            a[u] = a[P-1-u] = 0;
        }
    }
}

void setup() {
    auto& a = distance_to_allowed[1];
    a.assign(P, 1);
    mark(0, 0);
    for (int g : {10, 5, 2, 1}) {
        auto& b = distance_to_allowed[g];
        int p = P/g;
        if (g != 1) {
            b.assign(p, 0);
            for (int j = 0; j < g; ++j)
                for (int l = 0; l < p; ++l) b[l] |= a[l+j*p];
        }
        check(b[0] == 0);
        int distance = 0, count = 0;
        for (int l = p-1; l >= 0; --l) {
            if (b[l]) ++distance;
            else { distance = 0; ++count; }
            check(distance <= 65535);
            b[l] = static_cast<std::uint16_t>(distance);
        }
        std::cout << "Order " << g << ", allowed " << count << std::endl;
        if (g == 1) check(count == 84454296);
    }
}

// Closed-cell intersection in P-scaled units [start,start+width]/den.
// Subtract one numerator unit to include a possible left neighbor.
template<int g, int den>
inline bool possible(I start, I width) {
    I l = (start-1)/den;
    I h = (start+width)/den;
    return distance_to_allowed[g][l % (P/g)] <= h-l;
}

// r terms from the two first predecessors, m copies of Tz, others z.
// For r >= g-1 their choices contain a complete order-g fiber.
template<int g, int den>
bool projected(I i, int d) {
    for (int r = Q; r >= g-1; --r) {
        I shift = I(P) * ((r*d)%10 + 10) * (den/10);
        for (int m = 0; m <= Q-r; ++m) {
            I A = 10*Q-9*r+90*m;
            if (!possible<g,den>(A*i+shift, A)) return false;
        }
    }
    return true;
}

template<int den>
bool coarse(I i) {
    if (projected<10,den>(i,0)) return true;
    for (int d = 0; d < 2; ++d) if (projected<5,den>(i,d)) return true;
    for (int d = 0; d < 5; ++d) if (projected<2,den>(i,d)) return true;
    return false;
}

// Test the actual pair of first predecessor digits. At depth nine
// include z,Tz,T^2 z. At depth ten include T^3 z as well.
template<int den>
bool forward(I i, int r, int s) {
    I shift = I(P)*(s+10)*(den/10);
    for (int h = 0; h <= (den == 100 ? 0 : Q-r); ++h)
        for (int j = 0; j <= Q-r-h; ++j)
            for (int m = 0; m <= Q-r-h-j; ++m) {
                I A = 10*Q-9*r+90*m+990*j+9990*h;
                if (!possible<1,den>(A*i+shift, A)) return false;
            }
    return true;
}

template<int den>
bool first_pair(I i) {
    if (!forward<den>(i,0,0)) return false;
    bool ok[10] = {};
    for (int d = 0; d < 10; ++d) {
        ok[d] = true;
        for (int r = Q; r >= 1; --r)
            if (!forward<den>(i,r,r*d)) { ok[d] = false; break; }
    }
    for (int d = 1; d < 10; ++d) if (ok[d])
        for (int e = 0; e < d; ++e) if (ok[e]) {
            bool yes = true;
            for (int r = Q; r >= 2 && yes; --r)
                for (int u = 1; u < r; ++u)
                    if (!forward<den>(i,r,u*d+(r-u)*e)) { yes = false; break; }
            if (yes) return true;
        }
    return false;
}

// Explicit long division for the two adjacent nine-digit cells.
bool hole9(int cell) {
    for (int v : {cell, 999999999-cell})
        for (int h = 1; h <= 9; ++h)
            for (int r = 0; r < h; ++r) {
                I n = v + 1000000000LL*r;
                I q = n/h;
                bool ok = 11*(n%h) < h*(10-q%10);
                for (; q >= 10; q /= 10)
                    if (q%10 + (q/10)%10 > 9) ok = false;
                if (ok) return false;
            }
    return true;
}

struct Word { int j, extra; };
std::vector<Word> words[8];

void init_words(int k, int j, int extra) {
    if (k == 7) return;
    for (int a = 9; a >= 0; --a) if (a <= extra) {
        if (a) words[k+1].push_back({10*j+a, extra-a});
        init_words(k+1, 10*j+a, extra-a);
    }
}

// For a single predecessor chain at depth k write c for its code.
// Digits of j give multiplicities. Pad with extra terms from z and Tz.
struct Paths {
    I i;
    I origin[131];

    explicit Paths(I index) : i(index) {
        for (int t = 0; t <= 130; ++t) origin[t] = t*i % N;
    }

    bool test(int k, I c) const {
        I p = power[k], den = 100*p;
        for (auto w : words[k]) {
            I base = N*((w.j*c)%p)+i*w.j+N*p;
            for (int m = 0; m <= w.extra; ++m) {
                int t = w.extra+9*m;
                I start = base + origin[t]*p;
                I l = (start-1)/den, h = (start+w.j+t*p)/den;
                if (distance_to_allowed[1][l%P] > h-l) return false;
            }
        }
        return true;
    }

    bool extend(int k, I c) const {
        // For i=0 and these codes use j=148 at depth five.
        if (Q == 13 && i == 0 && k == 5 && (c == 1 || c == 99999)) return false;
        if (!test(k,c)) return false;
        if (k == 7) return true;
        for (int d = 0; d < 10; ++d)
            if (extend(k+1,c+d*power[k])) return true;
        return false;
    }

    void verify_code(int k, I c, I center) const {
        if (!test(k,c)) return;
        if (k == 7) {
            I residue = (c-center+power[7]) % power[7];
            check(residue == 1 || residue == power[7]-1);
            return;
        }
        for (int d = 0; d < 10; ++d)
            verify_code(k+1, c+d*power[k], center);
    }

    void classify() const {
        I a = (i < N/6 ? 0 : 1);
        // Entire interval [i,i+1]/N is within 10^-6 of a/3.
        check(3*i >= a*N-30000 && 3*(i+1) <= a*N+30000);
        I center = a*((power[7]-1)/3);
        for (int d = 0; d < 10; ++d)
            if (d != center%10) verify_code(1,d,center);
    }

    bool two() const {
        int count = 0;
        for (int d = 0; d < 10; ++d)
            if (extend(1,d) && ++count == 2) return true;
        return false;
    }
};

// Add every sum of eleven powers 10^-k, 1 <= k <= 7, or zeros.
// Iterate the offsets cyclically in a permuted order for early rejection.
void tail_cells() {
    std::vector<int> offsets{0};
    for (int k = 1; k <= 7; ++k)
        for (auto w : words[k]) if (w.extra >= 1)
            offsets.push_back(w.j * (P/power[k]));
    check(offsets.size() == 31768);
    auto raw = offsets;
    for (std::size_t j = 0; j < raw.size(); ++j)
        offsets[j] = raw[(j*65537ULL) % raw.size()];
    int count = 0;
    for (int i = 0; i < P; ++i) {
        bool ok = true;
        for (int d : offsets) if (distance_to_allowed[1][(i+d)%P]) {
            ok = false;
            break;
        }
        if (!ok) continue;
        ++count;
        bool legal = (i/10 == 0);
        for (int j = 0; j < 7; ++j) if (i/10 == power[j]) legal = true;
        check(legal);
    }
    std::cout << "Allowed tail cells " << count << std::endl;
    check(count == 25);
}

int main() {
    check(hole9(1479999) && hole9(1480000));
    setup();
    init_words(0,0,Q);
    std::array<I,5> count{};
    for (I a = 0; a < P/2; ++a) if (coarse<10>(a)) {
        ++count[0];
        for (I b = 10*a; b < 10*a+10; ++b) if (coarse<100>(b)) {
            ++count[1];
            if (!first_pair<100>(b)) continue;
            ++count[2];
            for (I i = 10*b; i < 10*b+10; ++i) if (first_pair<1000>(i)) {
                ++count[3];
                if (Paths(i).two()) {
                    ++count[4];
                    if (Q == 12) Paths(i).classify();
                }
            }
        }
    }
    for (I n : count) std::cout << n << ' ';
    std::cout << std::endl;
    if (Q == 13)
        check(count == std::array<I,5>{6413850,3137624,17795,7881,0});
    else {
        check(count == std::array<I,5>{10472659,14529058,53531,22991,52});
        tail_cells();
    }
}
