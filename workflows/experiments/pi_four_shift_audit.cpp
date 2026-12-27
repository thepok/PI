/*
Four positive decimal shifts, label experiment.
g++ -std=c++17 -O3 pi_four_shift_audit.cpp -o four
No inputs. Six-digit cells, plus smaller sharpness checks.
*/
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Row = std::vector<int>;
using Rows = std::vector<Row>;
using Mask = std::vector<std::uint8_t>;
constexpr int P = 1000000;

void check(bool ok) {
    if (!ok) throw std::runtime_error("Unexpected result");
}

// Mark both signs of 4b/9 + h D4, at a resolution of p cells.
void mark(Mask& hit, int scale = 1, int v = 0) {
    int p = int(hit.size());
    if (scale < p) {
        for (int d = 0; d+v%10 <= 4; ++d) mark(hit,10*scale,10*v+d);
        return;
    }
    for (int h = 1; h <= 9; ++h)
        for (int b = 0; b <= 9-h; ++b) {
            int z = 4*b*p+9*h*v;
            for (int i = z/9; 99LL*i < 11LL*z+h*(40-9*(v%10)); ++i)
                hit[i%p] = hit[p-1-i%p] = 1;
        }
}

Mask can(P);
bool compatible(int a, int b) {
    for (int j = 1; j <= 3; ++j)
        if (!can[(j*a+(4-j)*b)%P]) return false;
    return true;
}

Row initial() {
    Mask hit(P);
    mark(hit);
    check(std::count(hit.begin(),hit.end(),1) == 250948);
    check(!hit[8179] && !hit[P-8180]);
    for (int a = 0; a < P; ++a)
        for (int d = 0; d < 4; ++d)
            if (hit[(a+d)%P]) can[a] = 1;
    Mask alive(P);
    Row v;
    for (int i = 0; i < P; ++i) if (can[(4*i)%P]) {
        v.push_back(i);
        alive[i] = 1;
    }
    check(v.size() == 409624);
    // Delete words without a compatible predecessor or successor.
    while (true) {
        Row next;
        for (int i : v) {
            bool before = false, after = false;
            for (int d = 0; d <= 9; ++d) {
                int j = i/10+d*(P/10), k = (10*i+d)%P;
                if (alive[j] && compatible(i,j)) before = true;
                if (alive[k] && compatible(i,k)) after = true;
            }
            if (before && after) next.push_back(i);
            else alive[i] = 0;
        }
        if (next.size() == v.size()) break;
        v.swap(next);
    }
    check(v.size() == 21726);
    return v;
}

struct Graph {
    Row v;
    int n;
    Rows out, in, rel;
    // Timestamps avoid clearing temporary arrays for every search.
    int stamp = 0;
    Row good, from, to, queue;

    explicit Graph(Row words) : v(std::move(words)), n(int(v.size())),
        out(n), in(n), rel(n), good(n), from(n), to(n), queue(n) {
        Row id(P,-1);
        for (int i = 0; i < n; ++i) id[v[i]] = i;
        for (int i = 0; i < n; ++i)
            for (int d = 0; d <= 9; ++d) {
                int j = id[(10*v[i]+d)%P];
                if (j >= 0 && compatible(v[i],v[j])) {
                    out[i].push_back(j);
                    in[j].push_back(i);
                }
            }
    }

    // Determine the component containing i. If j>=0 require j in
    // this component, and use the extra four-term edge restriction.
    // Return its size (vertices in queue), or 0 if rejected.
    int component(int i, int j, bool first) {
        ++stamp;
        bool pair = j >= 0;
        auto edge = [&](int a, int b) {
            return !pair || can[(v[i]+v[j]+v[a]+v[b])%P];
        };
        if (pair) {
            Row both;
            std::set_intersection(rel[i].begin(),rel[i].end(),
                                  rel[j].begin(),rel[j].end(),
                                  std::back_inserter(both));
            for (int a : both) {
                int s = v[i]+v[j]+v[a];
                if (can[(s+v[i])%P] && can[(s+v[j])%P] && can[(s+v[a])%P])
                    good[a] = stamp;
            }
        } else if (!first) {
            for (int a : rel[i]) good[a] = stamp;
        }
        auto allowed = [&](int a) {
            if (first && good[a] != stamp && good[a] != -stamp)
                good[a] = compatible(v[i],v[a]) ? stamp : -stamp;
            return good[a] == stamp;
        };
        if (!allowed(i) || (pair && !allowed(j))) return 0;
        auto reach = [&](bool reverse) {
            const Rows& graph = reverse ? in : out;
            Row& seen = reverse ? to : from;
            queue[0] = i;
            seen[i] = stamp;
            int k = 1;
            for (int t = 0; t < k; ++t) {
                int a = queue[t];
                for (int b : graph[a]) {
                    if (seen[b] == stamp || (reverse && from[b] != stamp)) continue;
                    if (!allowed(b) || !edge(a,b)) continue;
                    seen[b] = stamp;
                    queue[k++] = b;
                }
            }
            return k;
        };
        reach(false);
        int k = reach(true);
        if (pair && to[j] != stamp) return 0;
        std::bitset<100> labels;
        bool branch = false;
        for (int t = 0; t < k; ++t) {
            int a = queue[t], count = 0;
            labels[v[a]/(P/100)] = true;
            for (int b : out[a]) if (to[b] == stamp && edge(a,b)) ++count;
            if (count >= 2) branch = true;
        }
        return branch && labels.count() >= 4 ? k : 0;
    }

    void run() {
        for (int pass = 0; pass < 3; ++pass) {
            Rows r(n);
            for (int i = 0; i < n; ++i) {
                if (pass && rel[i].empty()) continue;
                int k = component(i,-1,pass == 0);
                r[i] = Row(queue.begin(),queue.begin()+k);
                std::sort(r[i].begin(),r[i].end());
            }
            // Retain a pair only if both searches kept it.
            for (int i = 0; i < n; ++i) {
                rel[i].clear();
                for (int j : r[i])
                    if (std::binary_search(r[j].begin(),r[j].end(),i))
                        rel[i].push_back(j);
            }
            print("One");
        }
        for (int pass = 0; pass < 2; ++pass) {
            Rows r(n);
            for (int i = 0; i < n; ++i)
                for (int j : rel[i]) if (i <= j && component(i,j,false)) {
                    r[i].push_back(j);
                    if (j != i) r[j].push_back(i);
                }
            rel.swap(r);
            print("Two");
        }
        int count = 0;
        for (int i = 0; i < n; ++i) if (!rel[i].empty()) {
            int w = v[i], prev = -1, doubles = 0;
            for (int k = 0; k < 6; ++k, w /= 10) {
                int d = w%10;
                check(d == 4 || d == 5);
                doubles += d == prev;
                prev = d;
            }
            check(doubles <= 1);
            ++count;
        }
        check(count == 12);
    }

    void print(const char* type) const {
        int count = 0, pairs = 0;
        for (const auto& r : rel) {
            check(std::is_sorted(r.begin(),r.end()));
            if (!r.empty()) ++count;
            pairs += int(r.size());
        }
        std::cout << type << " " << count << " " << pairs << std::endl;
    }
};

// The alternating control gives no escape at depth five.
// Even at depth six the only possible unmarked cells are the
// two used in the proof, and only at limiting grid boundaries.
void alternating(int p) {
    Mask hit(p);
    mark(hit);
    Row values;
    for (int a : {0,1}) {
        int u = (5+a)*p;
        values.push_back(u);
        int sign = a == 0 ? -1 : 1;
        for (int t = p/10; t; t /= 10, sign = -sign) values.push_back(u+sign*t);
    }
    std::set<int> holes;
    for (int a : values) for (int b : values)
        for (int c : values) for (int d : values) {
            int s = a+b+c+d;
            for (int j : {(s/11)%p,((s-1)/11)%p}) if (!hit[j]) {
                check(s%11 == 0);
                holes.insert(j);
            }
        }
    if (p == 100000) check(holes.empty());
    else check(holes == std::set<int>{8179,p-8180});
    std::cout << "Alternating " << p << " " << holes.size() << std::endl;
}

// No single fixed interval can distinguish the classes.
void single() {
    constexpr int p = 10000;
    Mask hit(p);
    mark(hit);
    check(hit[0] && hit[p-1]);
    int run = 0;
    for (int i = 0; i < p; ++i) {
        run = hit[i] ? 0 : run+1;
        check(run <= 10);
    }
    Mask common(p,1);
    Row v{0};
    for (int k = 1; k < p; k *= 10) {
        v.push_back(k);
        v.push_back(2*k);
    }
    for (int b = 0; b < 3; ++b) {
        Mask seen(p);
        for (int i : v) for (int j : v) for (int k : v) for (int l : v)
            for (int r = -15; r <= 15; ++r)
                seen[(4*b*p/9+i+j+k+l+p+r)%p] = 1;
        for (int i = 0; i < p; ++i) common[i] &= seen[i];
    }
    check(std::count(common.begin(),common.end(),1) == 0);
    std::cout << "No common gap" << std::endl;
}

int main() {
    Graph(initial()).run();
    alternating(100000);
    alternating(P);
    single();
}
