// Enumerate all labelled graphs with specified size, vertex degree interval,
// forbidden edges, and forbidden triangles. Rows are decided exactly once.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>

namespace {
using Bits = unsigned;
using Rows = std::array<Bits, 18>;
using Emit = void (*)(const Bits*);
constexpr Bits bit(int i) { return 1U << i; }
int size(Bits b) { return std::popcount(b); }
int first(Bits b) { return std::countr_zero(b); }

struct Enumerator {
    int n, upper;
    const int* lower;
    const Bits* triangles;
    Emit emit;

    void run(Bits live, int left, const Rows& accepted, const Rows& banned) const {
        Rows available{};
        int min_need[18]{}, max_extra[18]{};
        Bits tight = 0, at_cap = 0;
        for (Bits it = live; it; it &= it - 1) {
            int i = first(it);
            if (size(accepted[i]) == upper) at_cap |= bit(i);
        }
        int possible_twice = 0, low_twice = 0, high_twice = 0;
        for (Bits it = live; it; it &= it - 1) {
            int i = first(it), degree = size(accepted[i]);
            available[i] = (at_cap & bit(i)) ? 0 : live & ~(at_cap | bit(i) | banned[i]);
            int neighbors = size(available[i]);
            min_need[i] = std::max(0, lower[i] - degree);
            max_extra[i] = std::min(upper - degree, neighbors);
            if (min_need[i] > max_extra[i]) return;
            if (min_need[i] == neighbors) tight |= bit(i);
            possible_twice += neighbors;
            low_twice += min_need[i];
            high_twice += max_extra[i];
        }
        if (2 * left < low_twice || high_twice < 2 * left) return;
        if (left == 0) {
            emit(accepted.data());
            return;
        }
        int row = -1, best = 1000;
        for (Bits it = live; it; it &= it - 1) {
            int i = first(it);
            int free = size(available[i] & ~tight);
            int score = 3 * free + std::min(free, max_extra[i] - min_need[i]);
            if (score < best) { row = i; best = score; }
        }
        if (row < 0) return;
        Bits must = available[row] & tight, choices = available[row] & ~tight;
        int lo = std::max(min_need[row], left - (possible_twice / 2 - size(available[row])));
        int hi = std::min({max_extra[row], left, min_need[row] + 2 * left - low_twice});
        for (Bits subset = choices;; subset = (subset - 1) & choices) {
            Bits chosen = must | subset;
            int degree = size(chosen);
            if (lo <= degree && degree <= hi) {
                bool ok = true;
                for (Bits it = chosen; it; it &= it - 1) {
                    int j = first(it);
                    int lost = size(chosen & available[j] & triangles[n * row + j]);
                    if (size(available[j]) - lost < min_need[j]) { ok = false; break; }
                }
                if (ok) {
                    Rows next = accepted, excluded = banned;
                    next[row] |= chosen;
                    for (Bits it = chosen; it; it &= it - 1) {
                        int j = first(it);
                        next[j] |= bit(row);
                        excluded[j] |= chosen & triangles[n * row + j];
                    }
                    run(live & ~bit(row), left - degree, next, excluded);
                }
            }
            if (!subset) break;
        }
    }
};
}

extern "C" __declspec(dllexport) void restricted_links(
    int n, int upper, int target, const int* lower, const Bits* triangles,
    const Bits* blocked, Emit emit) {
    if (n < 1 || n > 18 || upper < 0 || target < 0) return;
    Rows rejected{}, empty{};
    std::copy_n(blocked, n, rejected.begin());
    Enumerator{n, upper, lower, triangles, emit}.run(bit(n) - 1, target, empty, rejected);
}
