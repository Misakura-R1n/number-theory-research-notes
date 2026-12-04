#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

using U = std::uint64_t;
using I = __int128_t;

struct PrimeFilter {
    unsigned p;
    std::vector<unsigned char> allowed;
    std::vector<U> mask;
};

unsigned residue(I x, unsigned p) {
    auto v = x % p;
    return v < 0 ? unsigned(v + p) : unsigned(v);
}

unsigned inverse(unsigned a, unsigned p) {
    unsigned out = 1;
    for (unsigned k = p - 2; k; k >>= 1) {
        if (k & 1) out = U(out) * a % p;
        a = U(a) * a % p;
    }
    return out;
}

int main(int argc, char** argv) {
    // Arguments a,b,t0,count,output and hard offsets (a,b fit uint64).
    if (argc < 7) return 2;
    U a = std::stoull(argv[1]), b = std::stoull(argv[2]);
    U t0 = std::stoull(argv[3]), count = std::stoull(argv[4]);
    std::ofstream output(argv[5]);
    if (!output || !b || count > UINT64_MAX - t0) return 3;
    std::vector<unsigned> offsets;
    const bool universal = std::string(argv[6]) == "--universal";
    for (int i = universal ? 7 : 6; i < argc; ++i) offsets.push_back(std::stoul(argv[i]));
    std::vector<PrimeFilter> small, large;
    std::vector<bool> composite(20012);
    for (unsigned p = 2; p < composite.size(); ++p) {
        if (composite[p]) continue;
        for (unsigned k = p*p; k < composite.size(); k += p) composite[k] = true;
        if (universal && p <= 19) continue;
        PrimeFilter f{p, std::vector<unsigned char>(p, 1), {}};
        for (auto j : offsets) {
            const auto g = std::gcd(a > j ? a-j : j-a, b);
            const auto u = residue((I(a)-j)/g, p);
            const auto v = (b/g) % p;
            if (!v) {
                if (!u) return 4;
                continue;
            }
            f.allowed[U(p-u) * inverse(unsigned(v), p) % p] = 0;
        }
        if (std::count(f.allowed.begin(), f.allowed.end(), 0) == 0) continue;
        if (p <= 349) {
            for (unsigned i = 0; i < p; i++) {
                U mask = 0;
                for (unsigned bit = 0; bit < 64; bit++)
                    mask |= U(f.allowed[(i*64+bit)%p]) << bit;
                f.mask.push_back(mask);
            }
            small.push_back(std::move(f));
        } else {
            large.push_back(std::move(f));
        }
    }
    constexpr unsigned words = 8192;
    std::array<U, words> keep{};
    U found = 0;
    // Position absolute word boundaries so the mask tables require no shifted loads.
    for (U word = t0/64; word <= (t0+count-1)/64 && count; word += words) {
        const auto used = unsigned(std::min<U>(words, (t0+count-1)/64-word+1));
        std::fill_n(keep.begin(), used, UINT64_MAX);
        for (const auto& f : small) {
            unsigned done = 0, r = word % f.p;
            while (done < used) {
                unsigned take = std::min(f.p-r, used-done);
                for (unsigned i=0; i<take; i++) keep[done+i] &= f.mask[r+i];
                done += take;
                r = 0;
            }
        }
        for (unsigned i=0; i<used; i++) {
            for (U v = keep[i]; v; v &= v-1) {
                U t = (word+i)*64 + std::countr_zero(v);
                if (t < t0 || t >= t0+count) continue;
                bool ok = true;
                for (const auto& f : large) {
                    if (!f.allowed[t % f.p]) { ok = false; break; }
                }
                if (ok) { output << t << '\n'; ++found; }
            }
        }
    }
    std::cout << "sieved=" << count << " rough_tuples=" << found << '\n';
    return output ? 0 : 5;
}
