#pragma once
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
struct Frame { int v, w; };
Frame frame[28];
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
        frame[site[v][w]] = {v,w};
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
