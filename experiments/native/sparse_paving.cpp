// Sparse paving matroids of rank 5 on ten elements without M(K4) minor and without universally valid pairing.
//
// usage: sparse_paving DISTANCE S1 S2 ...
//
// Such a matroid is given by its set H of circuit-hyperplanes: 5-subsets of {0,...,9}, any two of which have a symmetric
// difference of at least four elements.  A pairing of the ground set is universally valid if none of its 32 transversals is in
// H, and there is an M(K4) minor if and only if H contains the sets Z+T1, ..., Z+T4 for a 2-set Z and the four triangles of a
// K4 on six other elements.  The program lists all H that contain the given sets S1, S2, ..., have no two different members with
// a symmetric difference smaller than DISTANCE, and satisfy both conditions.
//
// Search: take a pairing without transversal in the current family for which the fewest transversals are available, and branch
// over them.  A transversal that has been treated is excluded from the later branches.  When no such pairing is left, the line
// "members : number of sets that are still available" is written.  Every H as above consists of a family that is written and of
// some of the sets that are still available there: follow the branch of the first transversal that belongs to H.  So if all
// numbers are 0, the list is complete.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Family = std::array<std::uint64_t, 4>;  // a set of 5-subsets, as a bit vector of length 252

static int position[1024];
static std::vector<int> sets;
static std::vector<Family> conflict, pairings;
static std::vector<int> chosen;  // indices of the members of H
static unsigned long long nodes = 0, found = 0;

static bool has(const Family& f, int i) { return f[i >> 6] >> (i & 63) & 1; }
static void insert(Family& f, int i) { f[i >> 6] |= 1ULL << (i & 63); }
static void remove(Family& f, int i) { f[i >> 6] &= ~(1ULL << (i & 63)); }
static int common(const Family& a, const Family& b) {
    int n = 0;
    for (int w = 0; w < 4; w++) n += std::popcount(a[w] & b[w]);
    return n;
}

static void list_pairings(int used, std::array<int, 10> p, int k) {
    if (k == 5) {
        Family f{};
        for (int c = 0; c < 32; c++) {
            int x = 0;
            for (int i = 0; i < 5; i++) x |= 1 << p[2 * i + (c >> i & 1)];
            insert(f, position[x]);
        }
        pairings.push_back(f);
        return;
    }
    int i = std::countr_one(static_cast<unsigned>(used));
    for (int j = i + 1; j < 10; j++)
        if (!(used >> j & 1)) {
            p[2 * k] = i, p[2 * k + 1] = j;
            list_pairings(used | 1 << i | 1 << j, p, k + 1);
        }
}

// If a, b, c are Z+T1, Z+T2, Z+T3 for triangles of a K4, the set Z+T4, otherwise -1.  Two triangles have one common edge, and
// the fourth triangle consists of the edges that lie in exactly one of the other three.
static int fourth(int a, int b, int c) {
    const int z = a & b & c;
    if (std::popcount(static_cast<unsigned>(z)) != 2) return -1;
    a ^= z, b ^= z, c ^= z;
    for (int x : {a & b, a & c, b & c})
        if (std::popcount(static_cast<unsigned>(x)) != 1) return -1;
    return z | (a ^ b ^ c);
}

// The available sets after index i has been added to the chosen ones.
static Family restrict_to(Family available, int i) {
    for (int w = 0; w < 4; w++) available[w] &= ~conflict[i][w];
    remove(available, i);
    for (std::size_t a = 0; a < chosen.size(); a++)
        for (std::size_t b = 0; b < a; b++)
            if (int x = fourth(sets[chosen[a]], sets[chosen[b]], sets[i]); x >= 0) remove(available, position[x]);
    return available;
}

static std::vector<int> without(const std::vector<int>& open, int i) {
    std::vector<int> rest;
    rest.reserve(open.size());
    for (int p : open)
        if (!has(pairings[p], i)) rest.push_back(p);
    return rest;
}

static void search(Family available, const std::vector<int>& open) {
    nodes++;
    int best = -1, least = 1000;
    for (int p : open)
        if (int n = common(pairings[p], available); n < least) {
            best = p, least = n;
            if (n == 0) return;
        }
    if (best < 0) {
        found++;
        for (int i : chosen) std::printf("%d ", sets[i]);
        std::printf(": %d\n", common(available, available));
        return;
    }
    for (int w = 0; w < 4; w++)
        for (std::uint64_t bits = pairings[best][w] & available[w]; bits; bits &= bits - 1) {
            const int i = 64 * w + std::countr_zero(bits);
            const Family next = restrict_to(available, i);
            chosen.push_back(i);
            search(next, without(open, i));
            chosen.pop_back();
            remove(available, i);
        }
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    const int distance = std::atoi(argv[1]);
    for (int x = 0; x < 1024; x++)
        if (std::popcount(static_cast<unsigned>(x)) == 5) position[x] = static_cast<int>(sets.size()), sets.push_back(x);
    conflict.assign(sets.size(), Family{});
    for (std::size_t i = 0; i < sets.size(); i++)
        for (std::size_t j = 0; j < sets.size(); j++)
            if (i != j && std::popcount(static_cast<unsigned>(sets[i] ^ sets[j])) < distance) insert(conflict[i], static_cast<int>(j));
    list_pairings(0, {}, 0);
    Family available{};
    for (std::size_t i = 0; i < sets.size(); i++) insert(available, static_cast<int>(i));
    std::vector<int> open(pairings.size());
    for (std::size_t p = 0; p < open.size(); p++) open[p] = static_cast<int>(p);
    for (int a = 2; a < argc; a++) {
        const int i = position[std::atoi(argv[a])];
        if (!has(available, i)) return 1;
        available = restrict_to(available, i);
        chosen.push_back(i);
        open = without(open, i);
    }
    search(available, open);
    std::printf("nodes %llu found %llu\n", nodes, found);
}
