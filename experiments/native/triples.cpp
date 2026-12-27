// Three-node configurations.
//
// Nodes X, Y, Z are joined pairwise.  The links between X and Y, X and Z, Y and Z run over given lists of labelled
// configurations (one per line, "ports of the first-ports of the second") or, for "*", over all choices of a given
// number of links.  The composite relation on the free ports is computed explicitly and tested against every pairing.
//
// usage: triples TYPES X Y Z LIST_XY LIST_XZ LIST_YZ [number of links for "*"]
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
typedef vector<int> vi;
struct Ty {
    int n;
    vi R;
};
vector<vector<pair<int, int>>> load(string f, int t, int na, int nb) {
    vector<vector<pair<int, int>>> o;
    if (f == "*") {
        vi a(na);
        iota(a.begin(), a.end(), 0);  // choose sets, bijections
        for (int s = 0; s < (1 << na); s++)
            if (__builtin_popcount(s) == t)
                for (int r = 0; r < (1 << nb); r++)
                    if (__builtin_popcount(r) == t) {
                        vi p, q;
                        for (int i = 0; i < na; i++)
                            if (s >> i & 1) p.push_back(i);
                        for (int i = 0; i < nb; i++)
                            if (r >> i & 1) q.push_back(i);
                        do {
                            vector<pair<int, int>> z;
                            for (int i = 0; i < t; i++) z.push_back({p[i], q[i]});
                            o.push_back(z);
                        } while (next_permutation(q.begin(), q.end()));
                    }
        return o;
    }
    ifstream g(f);
    string s;
    while (g >> s) {
        int k = (s.size() - 1) / 2;
        vector<pair<int, int>> z;
        for (int i = 0; i < k; i++) z.push_back({s[i] - '0', s[k + 1 + i] - '0'});
        o.push_back(z);
    }
    return o;
}
int main(int c, char** v) {
    ifstream f(v[1]);
    map<string, Ty> T;
    string line;
    while (getline(f, line)) {
        istringstream s(line);
        string nm;
        Ty t;
        int z;
        s >> nm >> t.n >> z;
        while (z--) {
            int x;
            s >> x;
            t.R.push_back(x);
        }
        T[nm] = t;
    }
    Ty X = T.at(v[2]), Y = T.at(v[3]), Z = T.at(v[4]);
    int ts = c > 8 ? atoi(v[8]) : 0;
    auto A = load(v[5], ts, X.n, Y.n), B = load(v[6], ts, X.n, Z.n), C = load(v[7], ts, Y.n, Z.n);
    // index C by used ports of Z and Y
    map<int, vector<pair<int, int>>> byz;
    for (size_t i = 0; i < C.size(); i++) {
        int y = 0, z = 0;
        for (auto& p : C[i]) {
            y |= 1 << p.first;
            z |= 1 << p.second;
        }
        byz[z].push_back({y, (int)i});
    }
    int fr = X.n + Y.n + Z.n - 2 * (int)(A[0].size() + (B.empty() ? 0 : B[0].size()) + (C.empty() ? 0 : C[0].size()));
    vector<vector<int>> cubes;
    {
        function<void(vi, vector<array<int, 2>>)> g = [&](vi l, vector<array<int, 2>> p) {
            if (l.empty()) {
                vi t;
                int h = p.size();
                for (int b = 0; b < (1 << (h - 1)); b++) {
                    int x = 1 << p[0][0];
                    for (int i = 1; i < h; i++) x |= 1 << p[i][(b >> (i - 1)) & 1];
                    t.push_back(x);
                }
                cubes.push_back(t);
                return;
            }
            for (size_t i = 1; i < l.size(); i++) {
                auto l2 = l;
                l2.erase(l2.begin() + i);
                l2.erase(l2.begin());
                auto p2 = p;
                p2.push_back({l[0], l[i]});
                g(l2, p2);
            }
        };
        vi l(fr);
        iota(l.begin(), l.end(), 0);
        g(l, {});
    }
    long tot = 0, bad = 0;
    vector<int> stamp(1 << fr, 0);
    int st = 0;
    size_t hint = 0;
    for (auto& a : A) {
        int ux = 0, uy = 0;
        for (auto& p : a) {
            ux |= 1 << p.first;
            uy |= 1 << p.second;
        }
        // XY patterns: (freeX bits kept in place, freeY bits kept in place)
        map<int, vi> bk;
        for (int x : X.R) {
            int k = 0;
            for (size_t i = 0; i < a.size(); i++) k |= (x >> a[i].first & 1) << i;
            bk[k].push_back(x);
        }
        vector<pair<int, int>> XY;
        int full = (1 << a.size()) - 1;
        for (int y : Y.R) {
            int k = 0;
            for (size_t i = 0; i < a.size(); i++) k |= (y >> a[i].second & 1) << i;
            for (int x : bk[full ^ k]) XY.push_back({x, y});
        }
        for (auto& b : B) {
            int bx = 0, bz = 0;
            for (auto& p : b) {
                bx |= 1 << p.first;
                bz |= 1 << p.second;
            }
            if (bx & ux) continue;
            for (auto& kv : byz)
                if (!(kv.first & bz))
                    for (auto& yi : kv.second)
                        if (!(yi.first & uy)) {
                            auto& e = C[yi.second];
                            int kb = b.size(), kc = e.size(), kk = kb + kc;
                            tot++;
                            st++;
                            vi fx, fy, fz;
                            for (int i = 0; i < X.n; i++)
                                if (!((ux | bx) >> i & 1)) fx.push_back(i);
                            for (int i = 0; i < Y.n; i++)
                                if (!((uy | yi.first) >> i & 1)) fy.push_back(i);
                            for (int i = 0; i < Z.n; i++)
                                if (!((bz | kv.first) >> i & 1)) fz.push_back(i);
                            static vector<vi> Zb;
                            Zb.assign(1 << kk, {});
                            for (int z : Z.R) {
                                int k = 0, g = 0;
                                for (int i = 0; i < kb; i++) k |= (z >> b[i].second & 1) << i;
                                for (int i = 0; i < kc; i++) k |= (z >> e[i].second & 1) << (kb + i);
                                for (size_t i = 0; i < fz.size(); i++)
                                    g |= (z >> fz[i] & 1) << (fx.size() + fy.size() + i);
                                Zb[k].push_back(g);
                            }
                            int fk = (1 << kk) - 1;
                            for (auto& xy : XY) {
                                int k = 0;
                                for (int i = 0; i < kb; i++) k |= (xy.first >> b[i].first & 1) << i;
                                for (int i = 0; i < kc; i++) k |= (xy.second >> e[i].first & 1) << (kb + i);
                                auto& zz = Zb[fk ^ k];
                                if (zz.empty()) continue;
                                int g = 0;
                                for (size_t i = 0; i < fx.size(); i++) g |= (xy.first >> fx[i] & 1) << i;
                                for (size_t i = 0; i < fy.size(); i++) g |= (xy.second >> fy[i] & 1) << (fx.size() + i);
                                for (int h : zz) stamp[g | h] = st;
                            }
                            bool red = false;
                            for (size_t q = 0; q < cubes.size(); q++) {
                                size_t w = (q + hint) % cubes.size();
                                bool ok = true;
                                for (int m : cubes[w])
                                    if (stamp[m] != st) {
                                        ok = false;
                                        break;
                                    }
                                if (ok) {
                                    red = true;
                                    hint = w;
                                    break;
                                }
                            }
                            if (!red) bad++;
                        }
        }
    }
    printf("%s %s %s (%s,%s,%s) free %d configurations %ld irreducible %ld\n", v[2], v[3], v[4], v[5], v[6], v[7], fr,
           tot, bad);
}
