// Classification of small matroids from their definitions, independent of the Python package.
//
// Input: lines "n r b1 b2 ... " with bases as bitmasks.  For every matroid all block minors are formed from pairs (Z,
// S); each is tested for a universally valid pairing.  Minors M(K4) and J are found by comparing (M/Z)|S with all
// labelled copies. Output per (n, r): number of matroids, blocks, matroids that are strongly base reorderable, matroids
// without the two minors, and disagreements between the two properties.  Exits with status 1 if a disagreement occurs.
//
// usage: classify < matroids.txt        (add an argument to print one line for every irreducible block)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Ints;

static vector<vector<Ints>> cube[5];  // cube[k]: transversals of every pairing of 2k points

static void make_pairings(int k, Ints left, Ints partial, vector<Ints>& out) {
    if (left.empty()) {
        out.push_back(partial);
        return;
    }
    for (size_t i = 1; i < left.size(); i++) {
        Ints next = left, p = partial;
        p.push_back(1 << left[0]);
        p.push_back(1 << left[i]);
        next.erase(next.begin() + i);
        next.erase(next.begin());
        make_pairings(k, next, p, out);
    }
}

// canonical labelled copies as sorted basis lists
static set<Ints> copies(int n, const Ints& bases) {
    set<Ints> out;
    Ints p(n);
    iota(p.begin(), p.end(), 0);
    do {
        Ints image;
        for (int b : bases) {
            int y = 0;
            for (int i = 0; i < n; i++)
                if (b >> i & 1) y |= 1 << p[i];
            image.push_back(y);
        }
        sort(image.begin(), image.end());
        out.insert(image);
    } while (next_permutation(p.begin(), p.end()));
    return out;
}

static Ints from_matrix(const vector<Ints>& columns, int p) {  // bases of a full-rank matrix over GF(p)
    int n = columns.size(), r = columns[0].size();
    Ints out;
    for (int s = 0; s < 1 << n; s++)
        if (__builtin_popcount(s) == r) {
            vector<Ints> m;
            for (int i = 0; i < n; i++)
                if (s >> i & 1) m.push_back(columns[i]);
            bool full = true;
            for (int c = 0; c < r && full; c++) {
                int piv = -1;
                for (int i = c; i < r; i++)
                    if (m[i][c] % p) {
                        piv = i;
                        break;
                    }
                if (piv < 0) {
                    full = false;
                    break;
                }
                swap(m[c], m[piv]);
                for (int i = c + 1; i < r; i++)
                    while (m[i][c] % p)
                        for (int j = 0; j < r; j++) m[i][j] = (m[i][j] + m[c][j]) % p;
            }
            if (full) out.push_back(s);
        }
    return out;
}

int main(int argc, char**) {
    for (int k = 1; k <= 4; k++) {
        Ints pts(2 * k);
        iota(pts.begin(), pts.end(), 0);
        vector<Ints> ps;
        make_pairings(k, pts, {}, ps);
        for (auto& p : ps) {
            Ints t;
            for (int c = 0; c < 1 << k; c++) {
                int x = 0;
                for (int j = 0; j < k; j++) x |= p[2 * j + (c >> j & 1)];
                t.push_back(x);
            }
            cube[k].push_back({t});
        }
    }
    // M(K4): edges of K4 as differences over GF(2) with one coordinate removed; J: the matrix [I | A] over GF(3)
    const Ints mk4 = from_matrix({{1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {1, 1, 0}, {0, 1, 1}, {1, 0, 1}}, 2);
    const Ints j = from_matrix({{1, 0, 0, 0},
                                {0, 1, 0, 0},
                                {0, 0, 1, 0},
                                {0, 0, 0, 1},
                                {0, 1, 1, 1},
                                {1, 1, 0, 0},
                                {1, 0, 1, 0},
                                {1, 0, 0, 1}},
                               3);
    const set<Ints> copies_k4 = copies(6, mk4), copies_j = copies(8, j);

    struct Row {
        long matroids = 0, blocks = 0, sbro = 0, free_of_minors = 0, disagree = 0, irreducible = 0,
             irreducible_without_k4 = 0;
    };
    map<pair<int, int>, Row> rows;
    string line;
    bool bad = false;
    while (getline(cin, line)) {
        istringstream in(line);
        int n, r;
        in >> n >> r;
        Ints bases;
        int b;
        while (in >> b) bases.push_back(b);
        vector<char> is_basis(1 << n, 0);
        for (int x : bases) is_basis[x] = 1;
        vector<char> independent(1 << n, 0);
        for (int x : bases)
            for (int s = x;; s = (s - 1) & x) {
                independent[s] = 1;
                if (!s) break;
            }
        Row& row = rows[{n, r}];
        row.matroids++;
        bool sbro = true, has_k4 = false, has_j = false, whole_is_block = false, whole_reducible = true;
        const int full = (1 << n) - 1;
        for (int k = 1; k <= 4 && k <= r; k++)
            for (int z = 0; z <= full; z++) {
                if (__builtin_popcount(z) != r - k || !independent[z]) continue;
                const int rest = full ^ z;
                for (int s = rest; s; s = (s - 1) & rest) {
                    if (__builtin_popcount(s) != 2 * k) continue;
                    Ints pos;
                    for (int e = 0; e < n; e++)
                        if (s >> e & 1) pos.push_back(e);
                    vector<int> image(1 << (2 * k), 0);
                    Ints local;
                    bool split = false;
                    for (int x = 0; x < 1 << (2 * k); x++) {
                        for (int i = 0; i < 2 * k; i++)
                            if (x >> i & 1) image[x] |= 1 << pos[i];
                    }
                    for (int x = 0; x < 1 << (2 * k); x++)
                        if (__builtin_popcount(x) == k && is_basis[z | image[x]]) {
                            local.push_back(x);
                            if (is_basis[z | (s ^ image[x])]) split = true;
                        }
                    if (k == 3 && local.size() == mk4.size() && copies_k4.count(local)) has_k4 = true;
                    if (k == 4 && local.size() == j.size() && copies_j.count(local)) has_j = true;
                    if (!split) continue;
                    bool reducible = false;
                    for (auto& c : cube[k]) {
                        bool all = true;
                        for (int t : c[0])
                            if (!is_basis[z | image[t]]) {
                                all = false;
                                break;
                            }
                        if (all) {
                            reducible = true;
                            break;
                        }
                    }
                    if (!reducible) sbro = false;
                    if (n == 2 * r && k == r) {
                        whole_is_block = true;
                        whole_reducible = reducible;
                    }
                }
            }
        const bool free = !has_k4 && !has_j;
        row.blocks += whole_is_block;
        row.sbro += sbro;
        row.free_of_minors += free;
        row.disagree += sbro != free;
        bad |= sbro != free;
        if (whole_is_block && !whole_reducible) {
            row.irreducible++;
            row.irreducible_without_k4 += !has_k4;
            if (argc > 1) printf("irreducible block %s\n", line.c_str());
        }
    }
    for (auto& kv : rows) {
        const Row& w = kv.second;
        printf(
            "n=%d r=%d matroids=%ld blocks=%ld irreducible=%ld irreducible_without_MK4=%ld sbro=%ld no_MK4_no_J=%ld "
            "disagreements=%ld\n",
            kv.first.first, kv.first.second, w.matroids, w.blocks, w.irreducible, w.irreducible_without_k4, w.sbro,
            w.free_of_minors, w.disagree);
    }
    return bad;
}
