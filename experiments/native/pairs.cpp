// Two-node configurations.
//
// Two nodes with relations A and B are joined by t links.  The configuration is reducible if its composite relation on
// the free ports contains a pairing cube.  Balance forces the number m of pairs with one end at each node to satisfy m
// <= t and m = t (mod 2).  For every side, every choice of cross ports and every pairing of the other free ports, the
// sets of link patterns that extend each colouring are computed; a cube exists if and only if for two compatible
// choices all these sets meet.
//
// All choices of link ports and bijections are covered, up to automorphisms of the two relations and, if A = B,
// exchange of the nodes.
//
// usage: pairs TYPES A B t [list]
//   TYPES: lines "name ports count split split ..." with splits as bitmasks
//   list : also print the irreducible configurations as "ports of A-ports of B"
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef unsigned long long u64;
typedef vector<int> vi;
static int n = 0;  // number of ports of the node being processed
struct Opt {
    vector<vector<u64>>
        need; /* need[c]: minimal link-pattern sets over inner transversals, for colours c of the cross ports */
};
vector<vector<array<int, 2>>> pairings(vi l) {
    if (l.empty()) return {{}};
    vector<vector<array<int, 2>>> o;
    for (size_t i = 1; i < l.size(); i++) {
        vi r;
        for (size_t j = 1; j < l.size(); j++)
            if (j != i) r.push_back(l[j]);
        for (auto p : pairings(r)) {
            p.push_back({l[0], l[i]});
            o.push_back(p);
        }
    }
    return o;
}
// options of one side: S = ordered link ports, m cross ports; returns by m
map<int, vector<Opt>> options(const vector<char>& in, const vi& S, int t) {
    map<int, vector<Opt>> O;
    vi F;
    for (int i = 0; i < n; i++)
        if (find(S.begin(), S.end(), i) == S.end()) F.push_back(i);
    int f = F.size();
    // feasible link patterns for every colouring of F
    vector<u64> L(1 << f, 0);
    for (int x = 0; x < (1 << n); x++)
        if (in[x]) {
            int a = 0, b = 0;
            for (int i = 0; i < f; i++) a |= (x >> F[i] & 1) << i;
            for (int i = 0; i < t; i++) b |= (x >> S[i] & 1) << i;
            L[a] |= 1ULL << b;
        }
    for (int cr = 0; cr < (1 << f); cr++) {
        int m = __builtin_popcount(cr);
        if (m > t || ((m ^ t) & 1)) continue;
        vi C, I;
        for (int i = 0; i < f; i++) (cr >> i & 1 ? C : I).push_back(i);
        for (auto& P : pairings(I)) {
            Opt o;
            o.need.resize(1 << m);
            bool good = true;
            for (int c = 0; c < (1 << m) && good; c++) {
                int base = 0;
                for (int i = 0; i < m; i++) base |= (c >> i & 1) << C[i];
                vector<u64> v;
                for (int s = 0; s < (1 << P.size()); s++) {
                    int x = base;
                    for (size_t j = 0; j < P.size(); j++) x |= 1 << P[j][s >> j & 1];
                    if (!L[x]) {
                        good = false;
                        break;
                    }
                    v.push_back(L[x]);
                }
                if (!good) break;
                sort(v.begin(), v.end());
                v.erase(unique(v.begin(), v.end()), v.end());
                vector<u64> w;
                for (u64 a : v) {
                    bool dom = false;
                    for (u64 b : v)
                        if (b != a && (b & a) == b) dom = true;
                    if (!dom) w.push_back(a);
                }
                o.need[c] = w;
            }
            if (good) O[m].push_back(o);
        }
    }
    return O;
}

struct Type {
    string name;
    int n;
    vector<char> in;
    vi R;
    vector<vi> sub;
    vi mask;
    map<int, int> rep;
    long naut;
};
void prep(Type& T, int t) {
    n = T.n;
    auto& R = T.R;
    auto& in = T.in;
    T.sub.clear();
    T.mask.clear();
    T.rep.clear();
    T.naut = 0;
    for (int s = 0; s < (1 << n); s++)
        if (__builtin_popcount(s) == t) {
            vi S;
            for (int i = 0; i < n; i++)
                if (s >> i & 1) S.push_back(i);
            T.sub.push_back(S);
            T.mask.push_back(s);
            T.rep[s] = s;
        }
    auto fd = [&](int a) {
        while (T.rep[a] != a) a = T.rep[a];
        return a;
    };
    vi p(n, -1);
    vector<char> us(n, 0);
    vector<vi> pd(n, vi(n, 0));
    for (int x : R)
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if ((x >> i & 1) && (x >> j & 1)) pd[i][j]++;
    function<void(int)> rec = [&](int l) {
        if (l == n) {
            for (int x : R) {
                int y = 0;
                for (int i = 0; i < n; i++) y |= (x >> i & 1) << p[i];
                if (!in[y]) return;
            }
            T.naut++;
            for (int s : T.mask) {
                int y = 0;
                for (int i = 0; i < n; i++) y |= (s >> i & 1) << p[i];
                int a = fd(s), b = fd(y);
                if (a != b) T.rep[max(a, b)] = min(a, b);
            }
            return;
        }
        for (int q = 0; q < n; q++)
            if (!us[q]) {
                bool ok = true;
                for (int i = 0; i < l && ok; i++) ok = pd[i][l] == pd[p[i]][q];
                if (!ok) continue;
                p[l] = q;
                us[q] = 1;
                rec(l + 1);
                us[q] = 0;
            }
    };
    rec(0);
}
int main(int c, char** v) {
    ifstream f(v[1]);
    string line;
    map<string, Type> TT;
    while (getline(f, line)) {
        istringstream s(line);
        Type T;
        int z;
        s >> T.name >> T.n >> z;
        T.in.assign(1 << T.n, 0);
        while (z--) {
            int x;
            s >> x;
            T.R.push_back(x);
            T.in[x] = 1;
        }
        TT[T.name] = T;
    }
    Type A = TT.at(v[2]), B = TT.at(v[3]);
    int t = atoi(v[4]);
    prep(A, t);
    prep(B, t);
    bool same = A.name == B.name;
    auto reps = [&](Type& T) {
        vi r;
        for (size_t i = 0; i < T.sub.size(); i++)
            if (T.rep[T.mask[i]] == T.mask[i]) r.push_back(i);
        return r;
    };
    vi ra = reps(A), rb = reps(B);
    map<int, map<int, vector<Opt>>> OA, OB;
    n = A.n;
    for (int i : ra) OA[i] = options(A.in, A.sub[i], t);
    n = B.n;
    for (int i : rb) OB[i] = options(B.in, B.sub[i], t);
    vector<vi> perms;
    vi q(t);
    iota(q.begin(), q.end(), 0);
    do perms.push_back(q);
    while (next_permutation(q.begin(), q.end()));
    long tot = 0, bad = 0;
    int W = 1 << t;
    vector<string> badlist;
    for (int b : rb)
        for (auto& pi : perms) {
            vi tr(W);
            for (int l = 0; l < W; l++) {
                int y = 0;
                for (int i = 0; i < t; i++)
                    if (!(l >> i & 1)) y |= 1 << pi[i];
                tr[l] = y;
            }
            map<int, vector<Opt>> T;
            for (auto& kv : OB[b])
                for (auto& o : kv.second) {
                    Opt z;
                    z.need.resize(o.need.size());
                    for (size_t c = 0; c < o.need.size(); c++)
                        for (u64 a : o.need[c]) {
                            u64 y = 0;
                            for (u64 r = a; r; r &= r - 1) y |= 1ULL << tr[__builtin_ctzll(r)];
                            z.need[c].push_back(y);
                        }
                    T[kv.first].push_back(z);
                }
            for (int a : ra)
                if (!same || A.mask[a] <= B.mask[b]) {
                    tot++;
                    bool red = false;
                    for (auto& kv : OA[a]) {
                        int m = kv.first;
                        auto it = T.find(m);
                        if (it == T.end()) continue;
                        vi mp(m);
                        iota(mp.begin(), mp.end(), 0);
                        do {
                            vi cc(1 << m);
                            for (int c = 0; c < (1 << m); c++) {
                                int y = 0;
                                for (int i = 0; i < m; i++)
                                    if (!(c >> i & 1)) y |= 1 << mp[i];
                                cc[c] = y;
                            }
                            for (auto& x : kv.second) {
                                for (auto& y : it->second) {
                                    bool ok = true;
                                    for (int c = 0; c < (1 << m) && ok; c++)
                                        for (u64 s : x.need[c]) {
                                            for (u64 r : y.need[cc[c]])
                                                if (!(s & r)) {
                                                    ok = false;
                                                    break;
                                                }
                                            if (!ok) break;
                                        }
                                    if (ok) {
                                        red = true;
                                        break;
                                    }
                                }
                                if (red) break;
                            }
                            if (red) break;
                        } while (next_permutation(mp.begin(), mp.end()));
                        if (red) break;
                    }
                    if (!red) {
                        bad++;
                        if (badlist.size() < 100000) {
                            string z = "";
                            for (int i : A.sub[a]) z += to_string(i);
                            z += "-";
                            for (int i = 0; i < t; i++) z += to_string(B.sub[b][pi[i]]);
                            badlist.push_back(z);
                        }
                    }
                }
        }
    printf("%s %s t=%d automorphisms %ld %ld configurations %ld irreducible %ld", A.name.c_str(), B.name.c_str(), t,
           A.naut, B.naut, tot, bad);
    if (c > 5)
        for (auto& s : badlist) printf(" %s", s.c_str());
    puts("");
}
