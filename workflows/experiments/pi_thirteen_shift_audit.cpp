/*
Thirteen, twelve, eleven and ten positive decimal shifts. Label — experiment.
C++17. Example: g++ -std=c++17 -O3 pi_thirteen_shift_audit.cpp -o thirteen
Use -DTERMS=10 for recurrent pairs, -DTERMS=12 for the twelve-term classification, -DTERMS=11 for eleven terms.
No inputs. Uses about 390 MB. All interval endpoints are integers after scaling.
*/
#include <array>
#include <algorithm>
#include <map>
#include <set>
#include <unordered_set>
#include <utility>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

#ifndef TERMS
#define TERMS 13
#endif
constexpr int Q = TERMS;
static_assert(10 <= Q && Q <= 13);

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

    // Eleven terms, assuming z>0. Test ten terms on code c and
    // one at depth k on the other path with current code b.
    void other_path(I c, int k, I b) const {
        I d = power[6-k];
        for (int l = 1; l <= 6; ++l)
            for (auto w : words[l]) if (w.extra == 1) {
                I j = w.j * power[6-l];
                I base = 100*((c*j+b*d) % power[6]);
                I t = j+d;
                // At i=0 the scaled value is strictly above base.
                I lo = (i == 0 ? 0 : (i*t-1)/P);
                I hi = ((i+1)*t)/P;
                if (distance_to_allowed[1][(base+lo)%P] > hi-lo) return;
            }
        if (k == 6) {
            check((c == 3 || c == 6) && i+1 <= 10000);
            bool ok = b == 0;
            for (int l = 1; l <= 5; ++l)
                if (b == c*power[l]) ok = true;
            if (c == 6 && (b == 66000 || b == 660000)) ok = true;
            check(ok);
        } else {
            for (int a = 0; a < 10; ++a)
                other_path(c,k+1,b+a*power[k]);
        }
    }

    void eleven(I c) const {
        check(i+1 <= 100000);
        if (i == 0)
            check(c == 1 || c == 2 || c == 3 || c == 6 ||
                  c == power[7]-1 || c == power[7]-2 ||
                  c == power[7]-3 || c == power[7]-6);
        if (c == 3 || c == 6 || c == 6000006) {
            for (int d = 0; d < 10; ++d)
                if (d != c%10) other_path(c,1,d);
        } else if (c == power[7]-1) check(i == 0);
        else check(c == 1 || c == 1000001 || c == 2 ||
                   c == power[7]-2 || c == power[7]-3 || c == power[7]-6);
    }

    void verify_code(int k, I c, I center) const {
        if (!test(k,c)) return;
        if (k == 7) {
            if (Q == 11) { eleven(c); return; }
            I residue = (c-center+power[7]) % power[7];
            check(residue == 1 || residue == power[7]-1);
            return;
        }
        for (int d = 0; d < 10; ++d)
            verify_code(k+1, c+d*power[k], center);
    }

    void classify() const {
        if (Q == 11) {
            for (int d = 1; d < 10; ++d) verify_code(1,d,0);
            return;
        }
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

// Include the zero offset. Permute the rest for early rejection.
std::vector<int> shifts(int c, int m) {
    std::vector<int> a{0};
    for (int k = 1; k <= 7; ++k)
        for (auto w : words[k]) if (w.extra >= m)
            a.push_back((c*w.j*(P/power[k]))%P);
    auto raw = a;
    check(a.size() < 65537);
    for (std::size_t j = 0; j < a.size(); ++j)
        a[j] = raw[(j*65537ULL) % a.size()];
    return a;
}

// At m=1, skip all starts before the first possible allowed cell.
std::vector<int> intersect(int c, int first, int last, int slack) {
    std::vector<int> result;
    auto offsets = shifts(c,1);
    for (int i = first; i <= last; ) {
        int step = 0;
        for (int t : offsets) {
            int d = distance_to_allowed[1][(i+t+P-slack)%P];
            if (d > 2*slack) { step = d-2*slack; break; }
        }
        if (step) i += step;
        else { result.push_back(i); ++i; }
    }
    return result;
}

void recurrent_cells(int c, int expected) {
    auto cells = intersect(c,0,P-1,0);
    for (int m = 2; m <= 11; ++m) {
        auto offsets = shifts(c,m);
        std::vector<int> next;
        for (int i : cells) {
            bool yes = true;
            for (int t : offsets)
                if (distance_to_allowed[1][(m*i+t)%P] >= m) { yes = false; break; }
            if (yes) next.push_back(i);
        }
        cells.swap(next);
    }
    check(!cells.empty() && cells.front() == 0 && cells.back() != P-1);
    auto reach = [&](bool reverse) {
        std::vector<int> a{0};
        std::vector<bool> seen(cells.size());
        seen[0] = true;
        for (std::size_t k = 0; k < a.size(); ++k)
            for (std::size_t h = 0; h < cells.size(); ++h) if (!seen[h]) {
                int i = reverse ? cells[h] : a[k];
                int j = reverse ? a[k] : cells[h];
                if (i%power[7] == j/10) {
                    seen[h] = true;
                    a.push_back(cells[h]);
                }
            }
        return seen;
    };
    auto from = reach(false), to = reach(true);
    int count = 0;
    for (std::size_t k = 0; k < cells.size(); ++k) if (from[k] && to[k]) {
        ++count;
        bool legal = cells[k]/10 == 0;
        for (int j = 0; j < 7; ++j)
            if (cells[k]/10 == c*power[j]) legal = true;
        check(legal);
    }
    std::cout << "Coefficient " << c << ", cells in component " << count << std::endl;
    check(count == expected);
}

// Each depth-ten interval [i,i+1]/N is grouped with the other cases
// having the same depth-eight parent and the same last five code digits.
using Cases = std::vector<std::pair<I,I>>;
std::map<std::pair<I,I>, Cases> groups;

void record_paths(const Paths& p, int k, I c) {
    if (!p.test(k,c)) return;
    if (k == 7) {
        groups[{p.i/100,c%power[5]}].push_back({p.i,c});
        return;
    }
    for (int d = 0; d < 10; ++d)
        record_paths(p,k+1,c+d*power[k]);
}

void record_paths(I i) {
    Paths p(i);
    for (int d = 1; d < 10; ++d) record_paths(p,1,d);
}

using Cells = std::vector<int>;
using Offsets = std::vector<std::pair<int,int>>;

// m copies from the same recurrent cell, other terms from the path
// or z, with lo/N <= z <= hi/N. Return the first possible cell
// relative to m times the input index, and the number of possibilities.
Offsets ten_offsets(I lo, I hi, I c, int m, int depth) {
    Offsets a;
    const std::vector<Word> zero{{0,Q}};
    for (int k = 0; k <= depth; ++k)
        for (auto w : (k ? words[k] : zero)) if (w.extra >= m) {
            I p = power[k], den = 100*p;
            I A = w.j + (w.extra-m)*p;
            I start = (P/p)*((c*w.j)%p);
            I left = lo*A/den, right = (hi*A+den-1)/den;
            a.push_back({int((start+left)%P),int(m+right-left)});
        }
    auto raw = a;
    check(a.size() < 65537);
    for (std::size_t j = 0; j < a.size(); ++j)
        a[j] = raw[(j*65537ULL) % a.size()];
    return a;
}

int skip(int i, int m, const Offsets& a) {
    for (auto [start,length] : a) {
        int d = distance_to_allowed[1][(m*i+start)%P];
        if (d >= length) return d-length+1;
    }
    return 0;
}

Cells first_pass(I lo, I hi, I c) {
    auto a = ten_offsets(lo,hi,c,1,5);
    Cells cells;
    for (int i = 0; i < P; ) {
        int k = skip(i,1,a);
        if (k) i += k;
        else cells.push_back(i++);
    }
    return cells;
}

Cells filter(Cells cells, I lo, I hi, I c, int k) {
    for (int m = Q; m >= 1 && !cells.empty(); --m) {
        auto a = ten_offsets(lo,hi,c,m,k);
        Cells next;
        for (int i : cells) if (!skip(i,m,a)) next.push_back(i);
        cells.swap(next);
    }
    return cells;
}
// Strongly connected component of a specified eight-digit cell
// under overlap by seven digits. Reachability includes the root.
Cells component(const Cells& cells, int root) {
    std::unordered_set<int> all(cells.begin(),cells.end());
    if (!all.count(root)) return {};
    auto reach = [&](bool reverse) {
        std::unordered_set<int> seen{root};
        Cells a{root};
        for (std::size_t h = 0; h < a.size(); ++h)
            for (int d = 0; d < 10; ++d) {
                int i = reverse ? a[h]/10+d*power[7] : (10*a[h]+d)%P;
                if (all.count(i) && seen.insert(i).second) a.push_back(i);
            }
        return seen;
    };
    auto from = reach(false), to = reach(true);
    Cells result;
    for (int i : cells) if (from.count(i) && to.count(i)) result.push_back(i);
    return result;
}

// The anchor may be a cell boundary. Keep both possible components.
Cells retain(const Cells& cells, I lo, I hi, I c, int k) {
    I p = power[k], base = (P/p)*(c%p);
    I left = (N*base+lo*(P/p)+N*P-1)/N;
    I right = (N*base+hi*(P/p)+N*P)/N;
    Cells a;
    for (I l = left; l <= right; ++l) {
        auto b = component(cells,int(l%P));
        a.insert(a.end(),b.begin(),b.end());
    }
    std::sort(a.begin(),a.end());
    a.erase(std::unique(a.begin(),a.end()),a.end());
    return a;
}

void sparse_shape(const Cells& cells) {
    for (bool reflect : {false,true})
        for (int d = 1; d <= 9; ++d) {
            bool yes = true;
            for (int i : cells) {
                int v = reflect ? P-1-i : i;
                int gap = 8;
                for (int k = 0; k < 8; ++k, v /= 10) {
                    if (v%10) {
                        if (v%10 != d || gap < 4) yes = false;
                        gap = 0;
                    }
                    ++gap;
                }
            }
            if (yes) return;
        }
    check(false);
}

void ten_terms() {
    int paths = 0, nonempty = 0, triples = 0;
    for (const auto& entry : groups) {
        const auto& cases = entry.second;
        I c = entry.first.second;
        I lo = N, hi = 0;
        for (auto point : cases) {
            ++paths;
            lo = std::min(lo,point.first);
            hi = std::max(hi,point.first+1);
        }
        auto cells = retain(first_pass(lo,hi,c),lo,hi,c,5);
        cells = retain(filter(cells,lo,hi,c,5),lo,hi,c,5);
        for (auto [i,d] : cases) {
            auto a = retain(cells,i,i+1,d,7);
            a = retain(filter(a,i,i+1,d,7),i,i+1,d,7);
            if (a.empty()) continue;
            ++nonempty;
            std::set<int> pairs;
            for (int w : a) pairs.insert(w/power[6]);
            if (pairs.size() == 3) {
                ++triples;
                sparse_shape(a);
            } else check(pairs.size() == 1);
        }
    }
    std::cout << "Paths " << paths << ", groups " << groups.size()
              << ", nonempty " << nonempty << ", triples " << triples << std::endl;
    check(paths == 805 && groups.size() == 60 && nonempty == 331 && triples == 290);
}

// Division of a prefix and a scaled tail, avoiding large powers.
struct Division {
    int a, r, h;
    bool step(int d) {
        int b = (10*r+d)/h;
        r = (10*r+d)%h;
        if (a+b > 9) return false;
        a = b;
        return true;
    }

    bool head(int v, int width, int zeros, bool reflect) {
        int scale = 1;
        for (int j = 1; j < width; ++j) scale *= 10;
        while (scale) {
            int d = (v/scale)%10;
            if (!step(reflect ? 9-d : d)) return false;
            scale /= 10;
        }
        for (int j = 0; j < zeros; ++j)
            if (!step(reflect ? 9 : 0)) return false;
        return true;
    }

    bool possible(I lo, I hi, I den) {
        lo += r*den;
        hi += r*den;
        den *= h;
        for (int j = 0; j < 40; ++j) {
            lo *= 10;
            hi *= 10;
            if (a+lo/den > 9) return false;
            if (lo/den != hi/den) return true;
            a = int(lo/den);
            lo %= den;
            hi %= den;
        }
        return true;
    }
};

void marker_gaps() {
    // Additional zeros or nines do not change a surviving state.
    for (int h = 1; h <= 9; ++h)
        for (int r = 0; r < h; ++r)
            for (int a = 0; a <= 9; ++a)
                for (int d : {0,9}) {
                    Division state{a,r,h};
                    bool alive = true;
                    for (int j = 0; j < 7; ++j)
                        if (!state.step(d)) { alive = false; break; }
                    if (alive) {
                        auto prev = state;
                        check(state.step(d) && prev.a == state.a && prev.r == state.r);
                    }
                }
    const int w[] = {0,37,37,73,19,19,64,19,46,46};
    const int v[] = {0,31,11,43,11,1,20,11,41,43};
    for (int c = 1; c <= 9; ++c) {
        check(w[c]/10+w[c]%10 == 10);
        check(v[c]/10 <= w[c]/10 && v[c]%10 <= w[c]%10);
        for (int g = 4; g <= 10; ++g)
            for (int t : {10,100}) {
                int extra = w[c]-v[c];
                I den = 1000LL*9999*t;
                I lo = c*9999LL*(v[c]*t+(t == 10 ? extra : 0));
                I hi = c*10000LL*(v[c]*t+extra);
                check(0 < lo && lo <= hi && hi < den);
                for (bool reflect : {false,true})
                    for (int h = 1; h <= 9; ++h)
                        for (int r = 0; r < h; ++r) {
                            Division state{0,r,h};
                            if (!state.head(c*w[c],4,g-3,reflect)) continue;
                            check(!state.possible(reflect ? den-hi : lo,
                                                  reflect ? den-lo : hi,den));
                        }
            }
    }
    const int target[] = {0,0,0,0,37,19,0,55,73,55};
    for (int c : {4,5,7,8,9}) {
        check(target[c]/10+target[c]%10 == 10);
        for (bool reflect : {false,true})
            for (int h = 1; h <= 9; ++h)
                for (int r = 0; r < h; ++r) {
                    Division state{0,r,h};
                    check(!state.head(c*target[c],10,10,reflect));
                }
    }
    std::cout << "Excluded 126 gap intervals and five one-sided cells" << std::endl;
}

int main() {
    if (Q == 10) marker_gaps();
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
                    if (Q == 10) record_paths(i);
                    else if (Q <= 12) Paths(i).classify();
                }
            }
        }
    }
    for (I n : count) std::cout << n << ' ';
    std::cout << std::endl;
    if (Q == 10) {
        check(count == std::array<I,5>{24743521,130282564,42374,15017,135});
        ten_terms();
    } else if (Q == 13)
        check(count == std::array<I,5>{6413850,3137624,17795,7881,0});
    else if (Q == 12) {
        check(count == std::array<I,5>{10472659,14529058,53531,22991,52});
        tail_cells();
    } else {
        check(count == std::array<I,5>{16335744,48574408,28079,11320,63});
        check(intersect(1,90000000,99000000,1).empty());
        recurrent_cells(1,10);
        recurrent_cells(2,1);
        recurrent_cells(3,9);
        recurrent_cells(6,10);
    }
}
