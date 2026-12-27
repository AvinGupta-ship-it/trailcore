// Two-node configurations by explicit composition; an independent check of pairs.cpp.
//
// Every choice of t ports at each node and every bijection is formed, without any use of symmetry.  The composite relation on the
// 2(10 - t) free ports is computed as a set and tested against every pairing of the free ports.
//
// usage: explicit TYPES A t       prints the number of labelled configurations and of irreducible ones
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Ints;

static void cubes(Ints left, Ints pairs, vector<Ints>& out) {
    if (left.empty()) {
        const int k = pairs.size() / 2;
        Ints t;
        for (int c = 0; c < 1 << (k - 1); c++) {
            int x = 1 << pairs[0];
            for (int j = 1; j < k; j++) x |= 1 << pairs[2 * j + (c >> (j - 1) & 1)];
            t.push_back(x);
        }
        out.push_back(t);
        return;
    }
    for (size_t i = 1; i < left.size(); i++) {
        Ints rest = left, more = pairs;
        more.push_back(left[0]);
        more.push_back(left[i]);
        rest.erase(rest.begin() + i);
        rest.erase(rest.begin());
        cubes(rest, more, out);
    }
}

int main(int argc, char** argv) {
    if (argc < 4) return 2;
    ifstream file(argv[1]);
    string line;
    int n = 0;
    Ints relation;
    while (getline(file, line)) {
        istringstream in(line);
        string name;
        int ports, count, x;
        in >> name >> ports >> count;
        if (name != argv[2]) continue;
        n = ports;
        while (in >> x) relation.push_back(x);
    }
    const int t = atoi(argv[3]), f = n - t;
    if (!n || t < 1 || f < 1) return 2;
    Ints all(2 * f);
    iota(all.begin(), all.end(), 0);
    vector<Ints> cube;
    cubes(all, {}, cube);
    // for every ordered choice of link ports: colourings of the free ports, grouped by link pattern
    struct Side {
        vector<Ints> by_pattern;
    };
    auto side = [&](const Ints& ports) {
        Side s;
        s.by_pattern.assign(1 << t, {});
        Ints free;
        for (int i = 0; i < n; i++)
            if (find(ports.begin(), ports.end(), i) == ports.end()) free.push_back(i);
        for (int x : relation) {
            int a = 0, b = 0;
            for (int i = 0; i < t; i++) a |= (x >> ports[i] & 1) << i;
            for (int i = 0; i < f; i++) b |= (x >> free[i] & 1) << i;
            s.by_pattern[a].push_back(b);
        }
        return s;
    };
    vector<Side> sorted_choices, ordered_choices;
    for (int s = 0; s < 1 << n; s++) {
        if (__builtin_popcount(s) != t) continue;
        Ints p;
        for (int i = 0; i < n; i++)
            if (s >> i & 1) p.push_back(i);
        sorted_choices.push_back(side(p));
        do ordered_choices.push_back(side(p));
        while (next_permutation(p.begin(), p.end()));
    }
    vector<int> stamp(1 << (2 * f), 0);
    int now = 0;
    long total = 0, irreducible = 0;
    size_t start = 0;
    const int full = (1 << t) - 1;
    for (auto& a : sorted_choices)
        for (auto& b : ordered_choices) {
            now++;
            total++;
            for (int l = 0; l <= full; l++)
                for (int x : a.by_pattern[l])
                    for (int y : b.by_pattern[full ^ l]) stamp[x | y << f] = now;
            bool found = false;
            for (size_t i = 0; i < cube.size() && !found; i++) {
                const size_t j = (start + i) % cube.size();
                bool inside = true;
                for (int x : cube[j])
                    if (stamp[x] != now) {
                        inside = false;
                        break;
                    }
                if (inside) {
                    found = true;
                    start = j;
                }
            }
            irreducible += !found;
        }
    printf("%s t=%d labelled configurations %ld irreducible %ld\n", argv[2], t, total, irreducible);
}
