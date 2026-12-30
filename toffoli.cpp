// Exclude six controlled-NOTs and seven one-qubit sites for the Toffoli gate.
// This uses the six-site exclusion from verify.cpp for any controlled-NOT count.
#include "bell.hpp"
#include <algorithm>

using Line = std::array<int,9>;
constexpr int prime = 65521;
constexpr bool is_prime(int n) {
    for (int d = 2; d*d <= n; ++d) if (n % d == 0) return false;
    return n > 1;
}
static_assert(is_prime(prime));

// Full column rank modulo a prime certifies full rank over the reals.
struct Equations {
    Line basis[9]{};
    int rank = 0;
    void add(Line row, int n) {
        for (int i = 0; i < n; ++i) if (row[i] != 0) {
            Line& pivot = basis[i];
            if (pivot[i] == 0) {
                pivot = row;
                ++rank;
                return;
            }
            std::int64_t a = pivot[i], b = row[i];
            for (int j = i; j < n; ++j)
                row[j] = int((a * row[j] - b * pivot[j]) % prime);
        }
    }
};

// Local Bell indices use 2*x+z. The phase gauge is D=diag(1,i,i,1).
int gauge(int i) { return i == 1 || i == 2; }
int width(int i) { return i == 3 ? 1 : 3; }

struct Local {
    int id;
    int choice[3]{};
    Local(int g, int k) {
        auto [v,w] = frame[g];
        int x = k/8, z = k%8;
        id = 2 * dot(x,w) + dot(z,v);
        if (id == 3) choice[0] = k;
        else for (int h = 0; h < 3; ++h) {
            int delta = h ^ id;
            choice[h] = label(x ^ ((delta/2) * v), z ^ ((delta%2) * w));
        }
    }
};

using Transfer = std::array<std::array<int,64>,64>;

Transfer numerators(const Perm& p) {
    Transfer m{};
    for (int i = 0; i < 64; ++i) for (int u = 0; u < 8; ++u) {
        int x = p[u] ^ p[u ^ (i/8)];
        for (int z = 0; z < 8; ++z)
            m[i][label(x,z)] += dot(i%8,u) == dot(z,p[u]) ? 1 : -1;
    }
    return m;
}

struct Parts { Mask real, imag; };

Parts propagate(const Word& seq, int k) {
    Mask real = one(k), imag = 0;
    for (int g : seq) {
        Mask r = 0, h = 0;
        for (Mask m = real | imag; m; m &= m-1) {
            int j = std::countr_zero(m);
            Mask same = gates[g].same[j], other = gates[g].change[j];
            if (real & one(j)) { r |= same; h |= other; }
            if (imag & one(j)) { r |= other; h |= same; }
        }
        real = r;
        imag = h;
    }
    return {real,imag};
}

// The middle five sites must equal the target with the two end sites inverted.
// At fixed local input and output, the unknown coefficients form a nonzero
// outer product. Return true if a full-rank system forces it to vanish.
bool impossible_ends(const Word& w, const Transfer& m) {
    Word mid(w.begin()+1,w.end()-1);
    // The normalized phase squared has direction 1+i or 1-i up to a real factor.
    bool excluded[2]{};
    Equations eq[2][4][4]{};
    for (int i = 0; i < 64; ++i) {
        auto [r,h] = propagate(mid,i);
        Local a(w.front(),i);
        for (int j = 0; j < 64; ++j) {
            if (r & h & one(j)) continue;
            Local b(w.back(),j);
            for (int sign = 0; sign < 2; ++sign) if (!excluded[sign]) {
                int e = (sign == 0 ? 1 : -1);
                int re[4]{1,-e,-1,e};
                int im[4]{e,1,-e,-1};
                Line real{},imag{};
                int n = 0;
                for (int p = 0; p < width(a.id); ++p)
                for (int q = 0; q < width(b.id); ++q) {
                    int phase = (4 + gauge(p) - gauge(a.id)
                                   + gauge(b.id) - gauge(q)) % 4;
                    int y = m[a.choice[p]][b.choice[q]];
                    real[n] = re[phase] * y;
                    imag[n] = im[phase] * y;
                    ++n;
                }
                auto& system = eq[sign][a.id][b.id];
                if (!(r & one(j))) system.add(real,n);
                if (!(h & one(j))) system.add(imag,n);
                if (system.rank == n) excluded[sign] = true;
            }
            if (excluded[0] && excluded[1]) return true;
        }
    }
    return false;
}

bool commute(int a, int b) {
    return !dot(frame[a].w,frame[b].v) && !dot(frame[b].w,frame[a].v);
}

// Test every choice of outer sites obtainable by direct commutations.
bool eliminated(const Word& w, const Transfer& m) {
    int n = int(w.size());
    for (int a = 0; a < n; ++a) for (int b = n-1; b >= 0; --b) {
        if (a == b) continue;
        bool valid = true;
        for (int k = 0; k < a; ++k) if (!commute(w[a],w[k])) valid = false;
        for (int k = b+1; k < n; ++k) if (!commute(w[b],w[k])) valid = false;
        if (!valid) continue;
        Word s{w[a]};
        for (int k = 0; k < n; ++k) if (k != a && k != b) s.push_back(w[k]);
        s.push_back(w[b]);
        if (impossible_ends(s,m)) return true;
    }
    return false;
}

bool compatible(const Word& seq, const Support& want) {
    // Test sparse inputs first. The rest are always checked before acceptance.
    Mask early = gates[seq[0]].fixed & gates[seq[1]].fixed;
    for (Mask m : {early,~early})
        for (; m; m &= m-1) {
            int k = std::countr_zero(m);
            if (want[k] & ~both(seq,k)) return false;
        }
    return true;
}

int main() {
    prepare();
    // Append the sum CNOT once more to the 13-gate half-adder. The total
    // linear permutation cancels, leaving the swap of 3 and 7 as target.
    Word upper{site[4][4],site[4][6],site[4][7],site[4][5],
               site[4][4],site[1][1],site[2][2],site[2][3]};
    Perm toffoli{0,1,2,7,4,5,6,3};
    if (!compatible(upper,required(toffoli)) || eliminated(upper,numerators(toffoli)))
        return 2;
    std::puts("The 14-gate Toffoli circuit passes both necessary tests.");
    // The two circuits in seven.pdf have opposite site orders.
    Word seven{site[4][4],site[1][3],site[5][6],site[7][7],
               site[6][5],site[1][1],site[2][2]};
    Perm reduced{0,2,1,7,4,6,5,3};
    for (int i = 0; i < 2; ++i) {
        if (!compatible(seven,required(reduced)) || eliminated(seven,numerators(reduced)))
            return 3;
        std::reverse(seven.begin(),seven.end());
    }
    std::puts("The two seven-site circuits pass both necessary tests.");
    int total = 0, pass = 0;
    std::vector<unsigned> masks;
    for (unsigned x = 0; x < (1u << 15); ++x)
        if (std::popcount(x) == 7) masks.push_back(x);
    assert(masks.size() == 6435);

    for (int code = 0; code < 46656; ++code) {
        int number = code;
        Perm linear{0,1,2,3,4,5,6,7};
        Word slots;
        auto append = [&](int b) {
            int v = 0, w = 0;
            for (int j = 1; j < 8; ++j) if (linear[j] == b) v = j;
            for (int j : {1,2,4}) if (linear[j] & b) w |= j;
            assert(dot(v,w));
            slots.push_back(site[v][w]);
        };
        for (int j : {1,2,4}) append(j);
        for (int k = 0; k < 6; ++k) {
            int n = number % 6;
            number /= 6;
            int a = 1 << (n/2), b = 1 << ((n/2 + 1 + n%2) % 3);
            for (int& j : linear) if (j & a) j ^= b;
            append(a);
            append(b);
        }
        Perm p;
        for (int i = 0; i < 8; ++i) p[linear[i]] = i;
        std::swap(p[3],p[7]);
        Support want = required(p);
        Word w(7);
        for (unsigned m : masks) {
            int i = 0;
            for (; m; m &= m-1) w[i++] = slots[std::countr_zero(m)];
            ++total;
            if (!compatible(w,want)) continue;
            ++pass;
            // Allow free NOTs, collected in a final translation. This
            // changes signs in the transfer but not the required support.
            for (int k = 0; k < 8; ++k) {
                Perm shifted = p;
                for (int& u : shifted) u ^= k;
                if (!eliminated(w,numerators(shifted))) {
                    std::printf("Unresolved word %d, CNOT code %d, offset %d\n",
                                total, code, k);
                    return 1;
                }
            }
        }
        if ((code+1)%5000 == 0) {
            std::printf("Checked %d orders, %d passed the support test\n", code+1, pass);
            std::fflush(stdout);
        }
    }
    std::printf("Six CNOTs, seven sites: %d words, %d support candidates, 0 survivors\n",
                total, pass);
}
