// Clean-room C++17 exhaustive cyclic verifier for Fonollosa Conjecture 1 (n=7,8).
// Implements exact affine-orbit canonicalization (anchor 0, minimum gcd(diff, N) -> d,
// strictly increasing remaining residues) and exact multiset-sum prefix pruning.
// Compile: g++ -std=c++17 -O3 -Wall -Wextra -Werror cyclic_exhaustive_n7_n8.cpp -o cyclic_exhaustive_n7_n8

#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

static constexpr int MAXN = 260;
using Bits = std::bitset<MAXN>;

struct SearchState {
    int n = 0;
    int N = 0;
    int min_mod = 0;
    std::array<int, 12> A{};
    std::array<uint64_t, 12> prefix_counts{};
    std::vector<std::vector<int>> valid_sets;
    int layer_cases = 0;
    int min_gap = -1;
    int layer_failures = 0;
    int minimum_failures = 0;

    static int add_mod(int a, int b, int N) {
        int s = a + b;
        return s >= N ? s - N : s;
    }

    static int sub_mod(int a, int b, int N) {
        int s = a - b;
        return s < 0 ? s + N : s;
    }

    static Bits shift_bits(const Bits& src, int shift, int N) {
        if (shift == 0) return src;
        Bits out;
        // Shift circularly modulo N: bit i -> (i + shift) % N.
        // Using bitset shifts:
        // Low part: bits [0 .. N-shift-1] move up by shift.
        // High part: bits [N-shift .. N-1] move down by N-shift.
        // We mask out >= N via a precomputed mask if needed, or simple loop?
        // Actually bitset shift + mask is super fast!
        out = (src << shift);
        // Mask bits >= N handled by caller or below:
        out |= (src >> (N - shift));
        return out;
    }

    Bits mod_mask;

    void init_mask() {
        mod_mask.reset();
        for (int i = 0; i < N; ++i) mod_mask.set(i);
    }

    inline Bits rot(const Bits& b, int sh) const {
        if (sh == 0) return b;
        return ((b << sh) | (b >> (N - sh))) & mod_mask;
    }

    void check_terminal(const std::array<Bits, 12>& S) {
        // Record valid set
        std::vector<int> v(A.begin(), A.begin() + n);
        valid_sets.push_back(v);
        if (N < min_mod) {
            ++minimum_failures;
        }
        // Check doubling injectivity (no x != y with 2x == 2y mod N)
        bool dbl_inj = true;
        std::vector<uint8_t> seen(N, 0);
        for (int i = 0; i < n; ++i) {
            int d2 = (2 * A[i]) % N;
            if (seen[d2]) {
                dbl_inj = false;
                break;
            }
            seen[d2] = 1;
        }
        // Check parity balance for even N
        bool in_mlg_j4_premise = false;
        if (dbl_inj && n <= 8 && N <= ((1 << n) - 1)) {
            if (N % 2 == 1) {
                in_mlg_j4_premise = true;
            } else {
                int ev = 0, od = 0;
                for (int i = 0; i < n; ++i) {
                    if (A[i] % 2 == 0) ++ev;
                    else ++od;
                }
                if (ev >= 2 && od >= 2) {
                    in_mlg_j4_premise = true;
                }
            }
        }
        if (in_mlg_j4_premise) {
            // Compute K_4 = 2A + S_2 and compare against |S_3|
            Bits K4;
            for (int i = 0; i < n; ++i) {
                int d2 = (2 * A[i]) % N;
                K4 |= rot(S[2], d2);
            }
            int gap = static_cast<int>(K4.count()) - static_cast<int>(S[3].count());
            ++layer_cases;
            if (min_gap < 0 || gap < min_gap) min_gap = gap;
            if (gap < 0) ++layer_failures;
        }
    }

    // Exact validity check for extending prefix P = A[0..m-1] (sum = p) with x:
    // Competing multiset on P U {x} with r copies of x (0 <= r <= m+1, r != 1)
    // exists iff p + (1 - r) * x mod N is in S[m + 1 - r].
    void dfs(int m, int p, int min_x, int min_gcd, const std::array<Bits, 12>& S) {
        if (m == n) {
            check_terminal(S);
            return;
        }
        int rem = n - m;
        for (int x = min_x; x <= N - rem; ++x) {
            // Enforce minimality of gcd(diff, N) >= min_gcd for canonicalization
            bool gcd_ok = true;
            for (int i = 0; i < m; ++i) {
                if (std::gcd(x - A[i], N) < min_gcd) {
                    gcd_ok = false;
                    break;
                }
            }
            if (!gcd_ok) continue;

            // Exact multiset-sum validity test for P U {x}
            bool ok = true;
            // r = 0: p + x in S[m+1]
            // r = 2..m+1: p - (r-1)*x in S[m+1-r]
            int target0 = add_mod(p, x, N);
            if (S[m + 1].test(target0)) {
                ok = false;
            }
            if (ok) {
                int cur = p;
                for (int r = 2; r <= m + 1; ++r) {
                    cur = sub_mod(cur, x, N);
                    if (S[m + 1 - r].test(cur)) {
                        ok = false;
                        break;
                    }
                }
            }
            if (!ok) continue;

            // Update S_j(P U {x}): sequentially for j = 1..n (we need up to S[n] for future r=0 checks)
            std::array<Bits, 12> nextS = S;
            for (int j = 1; j <= n; ++j) {
                nextS[j] |= rot(nextS[j - 1], x);
            }

            A[m] = x;
            ++prefix_counts[m];
            dfs(m + 1, add_mod(p, x, N), x + 1, min_gcd, nextS);
        }
    }

    void run(int target_n, int mod_N) {
        n = target_n;
        N = mod_N;
        int lg = 0;
        while ((1 << (lg + 1)) <= n) ++lg;
        min_mod = (1 << n) - (1 << lg);
        init_mask();
        prefix_counts.fill(0);
        valid_sets.clear();
        layer_cases = 0;
        min_gap = -1;
        layer_failures = 0;
        minimum_failures = 0;

        // Every divisor d | N (d < N) can be the minimum gcd(diff, N).
        // Canonical representative has A[0] = 0, A[1] = d, and all remaining elements > d
        // with pairwise gcd >= d.
        for (int d = 1; d < N; ++d) {
            if (N % d != 0) continue;
            // Quick check: {0, d} valid iff 2d != d (i.e. d != 0) and 0 != d (always true for 0 < d < N),
            // wait: for m=2, {0, d}: r=0: (0+d) in S_2({0})={0} -> d==0 false;
            // r=2: 0 - d in S_0({0})={0} -> d==0 false. Always valid!
            // Also check there are at least n-2 residues > d.
            if (N - d - 1 < n - 2) continue;

            A[0] = 0;
            A[1] = d;
            ++prefix_counts[1];

            // Build S_j({0, d}) for j = 0..n
            std::array<Bits, 12> S;
            S[0].set(0);
            // First add 0: S_j({0}) = {0} for all j
            for (int j = 1; j <= n; ++j) S[j].set(0);
            // Then add d: S_j({0, d}) = S_j({0}) | rot(S_{j-1}({0, d}), d)
            for (int j = 1; j <= n; ++j) {
                S[j] |= rot(S[j - 1], d);
            }
            dfs(2, d, d + 1, d, S);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "Usage: " << argv[0] << " <n> <N_min> <N_max>\n";
        return 2;
    }
    int n = std::stoi(argv[1]);
    int nmin = std::stoi(argv[2]);
    int nmax = std::stoi(argv[3]);
    if (n < 3 || n > 10 || nmax >= MAXN) {
        std::cerr << "Parameters out of bounds\n";
        return 2;
    }
    SearchState st;
    for (int N = nmin; N <= nmax; ++N) {
        st.run(n, N);
        for (const auto& v : st.valid_sets) {
            std::cout << "VALID n=" << n << " N=" << N << " A=";
            for (int x : v) std::cout << " " << x;
            std::cout << "\n";
        }
        std::cout << "n=" << n << " N=" << N << " prefixes=";
        for (int j = 1; j < n; ++j) std::cout << " " << st.prefix_counts[j];
        std::cout << " layer_cases=" << st.layer_cases
                  << " min_gap=" << st.min_gap
                  << " layer_failures=" << st.layer_failures
                  << " minimum_failures=" << st.minimum_failures << "\n" << std::flush;
    }
    return 0;
}
