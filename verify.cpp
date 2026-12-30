// Exact Bell-support test for the half-adder. C++20, standard library only.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Mask = std::uint64_t;
using Perm = std::array<int, 8>;
using Support = std::array<Mask, 64>;
using Word = std::vector<int>;

int dot(int a, int b) { return std::popcount(unsigned(a & b)) % 2; }
int label(int x, int z) { return 8*x + z; }
Mask one(int index) { return Mask(1) << index; }

// Matrix support of P tensor P on sum_i (-1)^(z.i) |i,i+x>.
// The omitted factor in each matrix coefficient is 1/8.
Support required(const Perm& p) {
    Support rows{};
    for (int x = 0; x < 8; ++x) for (int z = 0; z < 8; ++z) {
        int sum[64]{};
        for (int i = 0; i < 8; ++i) for (int w = 0; w < 8; ++w) {
            int y = p[i] ^ p[i ^ x];
            sum[label(y,w)] += dot(z,i) == dot(w,p[i]) ? 1 : -1;
        }
        int norm = 0;
        for (int k = 0; k < 64; ++k) {
            if (sum[k] != 0) rows[label(x,z)] |= one(k);
            norm += sum[k]*sum[k];
        }
        assert(norm == 64);
    }
    return rows;
}

struct Step {
    Support same{}, change{};
    Mask fixed = 0;
};

std::vector<Step> gates;
int site[8][8], wire[8][8];

void prepare() {
    for (int v = 1; v < 8; ++v) for (int w = 1; w < 8; ++w) if (dot(v,w)) {
        Step gate;
        for (int x = 0; x < 8; ++x) for (int z = 0; z < 8; ++z) {
            int j = label(x,z);
            int a = dot(x,w), b = dot(z,v);
            // Local 11 is fixed. For 00,10,01 allow all three outputs.
            for (int c = 0; c <= 1; ++c) for (int d = 0; d <= 1; ++d) {
                if (a*b != c*d) continue;
                int k = label(x ^ ((a^c)*v), z ^ ((b^d)*w));
                if (((a+b) % 2) == ((c+d) % 2)) gate.same[j] |= one(k);
                else gate.change[j] |= one(k);
            }
            if (a && b) gate.fixed |= one(j);
        }
        site[v][w] = int(gates.size());
        gates.push_back(gate);
    }
    assert(gates.size() == 28);
    for (int a : {1,2,4}) for (int b : {1,2,4}) if (a != b) {
        Step gate;
        for (int x = 0; x < 8; ++x) for (int z = 0; z < 8; ++z) {
            int y = (x & a) ? (x ^ b) : x;
            int w = (z & b) ? (z ^ a) : z;
            gate.same[label(x,z)] = one(label(y,w));
        }
        wire[a][b] = int(gates.size());
        gates.push_back(gate);
    }
}

// Real and imaginary possibilities are propagated independently.
Mask both(const Word& sequence, int source) {
    Mask re = one(source), im = 0;
    for (int g : sequence) {
        const Step& step = gates[g];
        Mask r = 0, i = 0;
        for (Mask x = re; x; x &= x-1) {
            int j = std::countr_zero(x);
            r |= step.same[j];
            i |= step.change[j];
        }
        for (Mask x = im; x; x &= x-1) {
            int j = std::countr_zero(x);
            i |= step.same[j];
            r |= step.change[j];
        }
        re = r;
        im = i;
    }
    return re & im;
}

std::vector<Support> targets;

void all_targets() {
    // GL(3,2) followed on its right by a transposition of two nonzero points.
    for (int a = 1; a < 8; ++a) for (int b = 1; b < 8; ++b)
    for (int c = 1; c < 8; ++c) {
        if (a == b || c == a || c == b || c == (a^b)) continue;
        Perm p{0,a,b,a^b,c,a^c,b^c,a^b^c};
        for (int u = 1; u < 8; ++u) for (int v = u+1; v < 8; ++v) {
            std::swap(p[u],p[v]);
            targets.push_back(required(p));
            std::swap(p[u],p[v]);
        }
    }
    assert(targets.size() == 168*21);
}

bool possible_six(const Word& seq) {
    // Every permutation fixes the label 00. Test rows fixed by both
    // of the first two sites next, since these tend to be sparse.
    if (!(both(seq,0) & one(0))) return false;
    Mask early = gates[seq[0]].fixed & gates[seq[1]].fixed;
    Support avail;
    for (Mask m : {early,~early}) {
        for (; m; m &= m-1) {
            int j = std::countr_zero(m);
            avail[j] = both(seq,j);
            if (!avail[j]) return false;
        }
    }
    int first = 0;
    for (int j = 1; j < 64; ++j)
        if (std::popcount(avail[j]) < std::popcount(avail[first])) first = j;
    for (const Support& need : targets) {
        if (need[first] & ~avail[first]) continue;
        int i = 0;
        while (i < 64 && !(need[i] & ~avail[i])) ++i;
        if (i == 64) return true;
    }
    return false;
}

void unrestricted_cnot() {
    all_targets();
    Word seq(6);
    seq[0] = site[1][1];
    int count = 0;
    for (int code = 0; code < 28*28*28*28*28; ++code) {
        int r = code;
        for (int j = 1; j < 6; ++j) {
            seq[j] = r % 28;
            r /= 28;
        }
        if (possible_six(seq)) {
            std::puts("Unexpected candidate in the six-site test.");
            std::exit(1);
        }
        ++count;
    }
    std::printf("At most six single-qubit gates: %d words, 0 survivors\n", count);
    std::fflush(stdout);
}

const Support half = required(Perm{0,3,2,5,4,7,6,1});

bool possible_total(const Word& seq) {
    for (int i = 0; i < 64; ++i)
        if (half[i] & ~both(seq,i)) return false;
    return true;
}

void five_cnot() {
    // One bit per slot. The initial slots are on a,b,c. Each CNOT adds
    // a slot on its control and a slot on its target, in that order.
    int count = 0;
    Word seq;
    for (int code = 0; code < 6*6*6*6*6; ++code) {
        int r = code;
        Word all{site[1][1],site[2][2],site[4][4]};
        for (int j = 0; j < 5; ++j) {
            int n = r % 6;
            r /= 6;
            int a = 1 << (n/2);
            int b = 1 << ((n/2 + 1 + n%2) % 3);
            all.push_back(wire[a][b]);
            all.push_back(site[a][a]);
            all.push_back(site[b][b]);
        }
        for (unsigned mask = 0; mask < (1u << 13); ++mask) {
            if (std::popcount(mask) != 7) continue;
            int pos = 0;
            seq.clear();
            for (int g : all) {
                if (g >= 28 || (mask >> pos++ & 1u)) seq.push_back(g);
            }
            assert(seq.size() == 12 && pos == 13);
            if (possible_total(seq)) {
                std::puts("Unexpected candidate in the five-CNOT test.");
                std::exit(1);
            }
            ++count;
        }
    }
    std::printf("Five CNOTs and seven single-qubit gates: %d words, 0 survivors\n", count);
}

int main() {
    prepare();
    // Positive control. Each slot represents one arbitrary one-qubit gate.
    int a = site[1][1], b = site[2][2], c = site[4][4];
    int ac = wire[1][4], bc = wire[2][4], ab = wire[1][2];
    if (!possible_total({c,bc,c,ac,c,bc,c,ac,c,a,b,ab,b})) return 2;
    std::puts("The 13-gate circuit passes the necessary test.");
    unrestricted_cnot();
    five_cnot();
}
