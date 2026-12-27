/*
Nine positive decimal shifts. Label — experiment.
C++17. Example: g++ -std=c++17 -O3 pi_nine_shift_audit.cpp -o nine
No inputs. Uses about 220 MB. Interval endpoints are scaled integers.
*/
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

constexpr int Q = 9;
using I = std::int64_t;
constexpr int P = 100000000;
constexpr I N = 100 * I(P);
constexpr int power[] = {1, 10, 100, 1000, 10000, 100000, 1000000, 10000000};
std::vector<std::uint16_t> distance_to_allowed;

void check(bool ok) {
    if (!ok) throw std::runtime_error("Unexpected result");
}

// Mark every eight-digit open cell hit by a scaled legal prefix hull.
void mark(int k, int v) {
    if (k < 8) {
        for (int d = 0; d + v % 10 <= 9; ++d) mark(k+1, 10*v+d);
        return;
    }
    auto& a = distance_to_allowed;
    for (int h = 1; h <= 9; ++h) {
        for (int r = 0; 11*r < h*(10-v%10); ++r) {
            int u = (h*v+r) % P;
            a[u] = a[P-1-u] = 0;
        }
    }
}


void setup() {
    auto& a = distance_to_allowed;
    a.assign(P,1);
    mark(0,0);
    check(a.front() == 0);
    int distance = 0, count = 0;
    for (int i = P-1; i >= 0; --i) {
        if (a[i]) ++distance;
        else { distance = 0; ++count; }
        check(distance <= 65535);
        a[i] = static_cast<std::uint16_t>(distance);
    }
    check(count == 84454296);
}

// Closed-cell intersection in P-scaled units [start,start+width]/den.
// Subtract one numerator unit to include a possible left neighbor.
template<int den>
inline bool possible(I start, I width) {
    I l = (start-1)/den;
    I h = (start+width)/den;
    return distance_to_allowed[l % P] <= h-l;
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
                if (!possible<den>(A*i+shift, A)) return false;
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
                if (distance_to_allowed[l%P] > h-l) return false;
            }
        }
        return true;
    }


    bool extend(int k, I c) const {
        if (!test(k,c)) return false;
        if (k == 7) return true;
        for (int d = 0; d < 10; ++d)
            if (extend(k+1,c+d*power[k])) return true;
        return false;
    }

    bool two() const {
        int count = 0;
        for (int d = 0; d < 10; ++d)
            if (extend(1,d) && ++count == 2) return true;
        return false;
    }

    void collect(int k, I c, std::vector<I>& v) const {
        if (!test(k,c)) return;
        if (k == 7) { v.push_back(c); return; }
        for (int d = 0; d < 10; ++d)
            collect(k+1,c+d*power[k],v);
    }
};

using Cells = std::vector<int>;
using Offsets = std::vector<std::pair<int,int>>;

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

// A translated no-11 decimal consists of a repeated digit b and
// isolated b+c, or the two-digit block (b+1)(b+c-10) after a carry.
bool shape(const Cells& cells) {
    std::array<bool,100> pairs{};
    for (int i : cells) pairs[i/power[6]] = true;
    for (bool reflect : {false,true})
        for (int b = 0; b <= 8; ++b)
            for (int c = 1; c <= 9; ++c) {
                auto q = pairs;
                auto edge = [&](int a, int d) {
                    int u = 10*a+d;
                    q[reflect ? 99-u : u] = false;
                };
                edge(b,b);
                if (b+c <= 9) {
                    edge(b,b+c);
                    edge(b+c,b);
                } else {
                    int d = b+c-10;
                    edge(b,b+1);
                    edge(b+1,d);
                    edge(d,b);
                    edge(d,b+1);
                }
                if (std::none_of(q.begin(),q.end(),[](bool x){return x;})) return true;
            }
    return false;
}

// values[k][s] holds all numerators below 10^k with digit sum s.
std::vector<I> values[8][10];
void setup_values() {
    init_words(0,0,Q);
    for (int k = 0; k <= 7; ++k) {
        values[k][0].push_back(0);
        for (int j = 1; j <= k; ++j)
            for (auto w : words[j])
                values[k][Q-w.extra].push_back(w.j*power[k-j]);
    }
}

// Use m terms from one recurrent cell. Choose the other terms
// from z or either backward path. A zero second depth omits that path.
struct Test {
    I lo, hi, c, d;
    int k, l;

    Offsets offsets(int m) const {
        I p = power[k], den = 100*p, q = power[k-l];
        Offsets a;
        for (int s = 0; s <= Q-m; ++s)
            for (int t = 0; t <= Q-m-s; ++t)
                for (I j : values[k][s])
                    for (I y : values[l][t]) {
                        I u = y*q, A = j+u+(Q-m-s-t)*p;
                        I base = (P/p)*((c*j+d*u)%p);
                        I left = lo*A/den, right = (hi*A+den-1)/den;
                        a.push_back({int((base+left)%P),int(m+right-left)});
                    }
        std::sort(a.begin(),a.end());
        a.erase(std::unique(a.begin(),a.end()),a.end());
        auto raw = a;
        check(a.size() % 65537 != 0);
        for (std::size_t j = 0; j < a.size(); ++j)
            a[j] = raw[(j*65537ULL) % raw.size()];
        return a;
    }

    bool resolves(bool final = false) const {
        I p = power[k], b = (P/p)*c;
        I left = (N*b+lo*(P/p)+N*P-1)/N;
        I right = (N*b+hi*(P/p)+N*P)/N;
        std::array<Offsets,Q+1> tests;
        for (int m = 1; m <= Q; ++m) tests[m] = offsets(m);
        std::unordered_set<int> seen;
        Cells a;
        // Search backwards from every possible cell of the first anchor.
        auto visit = [&](int i) {
            if (!seen.insert(i).second) return;
            for (int m = 1; m <= Q; ++m)
                for (auto [start,length] : tests[m])
                    if (distance_to_allowed[(m*i+start)%P] >= length) return;
            a.push_back(i);
        };
        for (I root = left; root <= right; ++root) visit(int(root%P));
        for (std::size_t h = 0; h < a.size(); ++h) {
            if (a.size() > 1000) {
                check(!final);
                return false; // Defer this case, never prune it.
            }
            for (int j = 0; j < 10; ++j) visit(a[h]/10+j*power[7]);
        }
        a = retain(a,lo,hi,c,k);
        if (l > 0) a = retain(a,lo,hi,d,l);
        if (shape(a)) return true;
        if (final) {
            check(lo == 0 && hi == 1 && c == 999999 && a.size() == 85);
            check(d == 0 || d == 9000 || d == 9900 || d == 9990);
            for (int i : a) check(i/power[6] != 0); // No leading 00, so z=0.
        }
        return false;
    }
};

using Codes = std::map<I,std::vector<I>>;
using Key = std::pair<I,I>;
using Triple = std::tuple<I,I,I>;

Codes initial() {
    Codes cases;
    I n9 = 0, n10 = 0, paths = 0;
    for (I b = 0; b < (N/10+17)/18; ++b) {
        if (!first_pair<100>(b)) continue;
        ++n9;
        for (I i = 10*b; i < 10*b+10; ++i) if (first_pair<1000>(i)) {
            ++n10;
            Paths p(i);
            if (!p.two()) continue;
            auto& v = cases[i];
            for (int d = 0; d < 10; ++d) p.collect(1,d,v);
            paths += I(v.size());
        }
    }
    std::cout << "Intervals " << n9 << " " << n10 << " " << cases.size()
              << ", codes " << paths << std::endl;
    check(n9 == 61856 && n10 == 17988 && cases.size() == 2371 && paths == 315128);
    return cases;
}

int main() {
    setup();
    setup_values();
    auto cases = initial();
    // Try each path with a nonzero units digit. Coarsen to depth five.
    std::map<Key,Key> groups;
    for (const auto& [i,v] : cases)
        for (I c : v) if (c%10) {
            auto& x = groups[{i/10,c%power[5]}];
            if (x.second == 0) x.first = i;
            x.second = i+1;
        }
    std::set<Key> left;
    for (auto [g,u] : groups)
        if (!Test{u.first,u.second,g.second,0,5,0}.resolves()) left.insert(g);
    std::cout << "One path " << groups.size() << " " << left.size() << std::endl;
    check(groups.size() == 6520 && left.size() == 482);

    // Every nonzero-unit path in an unresolved pair must remain above.
    std::set<Triple> pairs, remain;
    for (const auto& [i,v] : cases) {
        std::set<I> first, second;
        for (I c : v) {
            if (c%10 && !left.count({i/10,c%power[5]})) continue;
            if (c%10) first.insert(c%power[5]);
            second.insert(c%power[3]);
        }
        for (I c : first)
            for (I d : second) if (c%10 != d%10) pairs.insert({i/10,c,d});
    }
    for (auto [b,c,d] : pairs)
        if (!Test{10*b,10*b+10,c,d,5,3}.resolves()) remain.insert({b,c,d});
    std::cout << "Two paths " << pairs.size() << " " << remain.size() << std::endl;
    check(pairs.size() == 1153 && remain.size() == 139);

    // Refine surviving keys. Overcounting possible second paths is safe.
    std::set<Triple> fine;
    for (const auto& [i,v] : cases) {
        std::set<I> first, second;
        for (I c : v) {
            if (c%10 && left.count({i/10,c%power[5]})) first.insert(c%power[6]);
            second.insert(c%power[4]);
        }
        for (I c : first)
            for (I d : second) if (remain.count({i/10,c%power[5],d%power[3]}))
                fine.insert({i,c,d});
    }
    int last = 0;
    for (auto [i,c,d] : fine)
        if (!Test{i,i+1,c,d,6,4}.resolves(true)) ++last;
    std::cout << "Refined " << fine.size() << " " << last << std::endl;
    check(fine.size() == 3505 && last == 4);
    // Each remaining case forces z=0. Repeat zero on the second path.
    check(Test{0,0,999999,0,6,4}.resolves());
    std::cout << "Exact zero passed" << std::endl;
}
