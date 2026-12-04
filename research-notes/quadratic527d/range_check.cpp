#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;

U mod_power(U a, unsigned int b, U p) {
    U t = 1;
    while (b) {
        if (b & 1) t = t * a % p;
        a = a * a % p;
        b >>= 1;
    }
    return t;
}

U capped_power(U base, int exponent, U cap) {
    U result = 1;
    for (int j = 0; j < exponent; ++j) {
        if (base > cap / result) return cap;
        result *= base;
    }
    return result;
}

U isqrt(U a) {
    U t = std::sqrt((long double)a);
    while ((t+1)*(t+1) <= a) ++t;
    while (t*t > a) --t;
    return t;
}

// For 4k²+1 every prime factor is 1 mod 4. Sieve the two roots for k
// modulo p; any composite F(k) has a prime factor at most 2k.
std::vector<int> smallest_factors(int size) {
    std::vector<bool> is_prime(2*size+1, true);
    for (int i = 2; i*i <= 2*size; ++i) {
        if (is_prime[i]) {
            for (int j = i*i; j <= 2*size; j += i) is_prime[j] = false;
        }
    }
    std::vector<int> factor(size+1, 0);
    for (int p = 5; p <= 2*size; p += 4) {
        if (!is_prime[p]) continue;
        U a = 2;
        while (mod_power(a, (p-1)/2, p) != U(p-1)) ++a;
        U root = mod_power(a, (p-1)/4, p);
        int r = (root * ((p+1)/2)) % p;
        for (int representative : {r, p-r}) {
            for (int k = representative; k <= size; k += p) {
                if (!factor[k]) factor[k] = p;
            }
        }
    }
    return factor;
}

void add_interval(std::vector<int>& changes, U lo, U hi) {
    if (lo <= hi) {
        ++changes[lo];
        --changes[hi+1];
    }
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    int N = std::atoi(argv[1]);
    if (N < 1 || N > 100000000) return 1;
    auto factor = smallest_factors(N);
    std::vector<int> top(N+2), bottom(N+2);
    for (int k = 1; k <= N; ++k) {
        U F = 4ULL*k*k + 1;
        U p = factor[k] ? factor[k] : F;
        U right = std::min<U>(N, 2ULL*k-1);
        U p5 = capped_power(p, 5, right*right+1);
        add_interval(bottom, k, std::min(right, isqrt(p5-1)));
        if (p == F) continue;
        // p > 2 ceil(cuberoot(4x²+1)) ensures F(k)<p³. The
        // cofactor is then prime and is distinct since 4k²+1 is not square.
        U p3 = capped_power((p-1)/2, 3, 4*right*right+1);
        U upper = std::min(right, isqrt((p3-1)/4));
        U gap = F/p-p;
        for (U x = k; x <= upper; ) {
            U level = std::bit_width(x+2)-1;
            U end = std::min(upper, (U(1)<<(level+1))-3);
            // floor(x / level²) < gap iff x < level² gap.
            U gap_bound = gap > upper/(level*level) ? upper : gap*level*level-1;
            add_interval(top, x, std::min(end, gap_bound));
            x = end+1;
        }
    }
    U n = 0, d = 0, best_n = 0, best_d = 1;
    int best_x = 0;
    for (int x = 0; x <= N; ++x) {
        n += top[x]; d += bottom[x];
        if (20*n > 7*d) {
            std::cout << "counterexample x=" << x << " numerator=" << n << " denominator=" << d << '\n';
            return 2;
        }
        if (n*best_d > d*best_n) { best_n=n; best_d=d; best_x=x; }
        if (x == 450 || x == 2000 || x == N) {
            std::cout << "through x=" << x << " local numerator=" << n << " denominator=" << d
                      << " max x=" << best_x << " max numerator=" << best_n
                      << " max denominator=" << best_d << '\n';
        }
    }
}
