// Enumerate labelled link graphs. Each branch fully decides a vertex row.
// ABI matches links17.dll. A parent triple ijk forbids the triangle ij,jk,ki.
// Production build: g++ -O3 -std=c++20 -mpopcnt -fno-tree-vectorize -DROW_PACK_BOUND
// -DROW_TWINS -shared -static-libgcc -static-libstdc++ row_links17.cpp -o row_orbits17.dll
#include <algorithm>
#include <bit>
#include <cstdint>

namespace {
constexpr int limit = 19;
using Bits = unsigned;
using Emit = void (*)(const Bits*);
using EmitOrbit = void (*)(const Bits*, unsigned);
inline Bits vertex(int i) { return 1U << i; }
inline int size(Bits s) { return std::popcount(s); }
inline int first(Bits s) { return std::countr_zero(s); }

struct Frame {
    Bits adj[limit]{};
    Bits forbidden[limit]{};
};

struct Search {
    const int* need;
    const Bits* triples;
    int n;
    Emit emit;
    EmitOrbit emit_orbit;

    struct Pair { int a, b; };
    Pair twins[limit/2]{};
    int twin_count = 0;

    void detect_twins() {
        Bits used = 0;
        for (int a = 0; a < n; ++a) {
            if (used & vertex(a)) continue;
            for (int b = a+1; b < n; ++b) {
                if ((used & vertex(b)) || need[a] != need[b]) continue;
                const Bits outside = ~(vertex(a) | vertex(b));
                bool equal = true;
                for (int j = 0; j < n; ++j) {
                    if (j == a || j == b) continue;
                    if ((triples[n*a+j] ^ triples[n*b+j]) & outside) { equal = false; break; }
                }
                if (equal) {
                    twins[twin_count++] = {a,b};
                    used |= vertex(a) | vertex(b);
                    break;
                }
            }
        }
    }

    void emit_swaps(const Bits* rows, Bits swaps) const {
        if (!swaps) { emit(rows); return; }
        const int i = first(swaps);
        swaps &= swaps - 1;
        emit_swaps(rows, swaps);
        const auto [a,b] = twins[i];
        Bits copy[limit];
        std::copy_n(rows,n,copy);
        std::swap(copy[a],copy[b]);
        const Bits both = vertex(a) | vertex(b);
        for (int j=0; j<n; ++j) {
            const Bits meet = copy[j] & both;
            if (meet && meet != both) copy[j] ^= both;
        }
        emit_swaps(copy, swaps);
    }

    void walk(Bits live, int left, const Frame& frame, Bits swaps) const {
        Bits available[limit], tight = 0;
#ifdef ROW_PACK_BOUND
        Bits zero_demand = 0;
#endif
        int capacity[limit], demand[limit], total_capacity = 0, total_demand = 0;
        for (Bits it = live; it; it &= it - 1) {
            int i = first(it);
            available[i] = live & ~(vertex(i) | frame.forbidden[i]);
            capacity[i] = size(available[i]);
            demand[i] = std::max(0, need[i] - size(frame.adj[i]));
            if (capacity[i] < demand[i]) return;
            if (capacity[i] == demand[i]) tight |= vertex(i);
#ifdef ROW_PACK_BOUND
            if (demand[i] == 0) zero_demand |= vertex(i);
#endif
            total_capacity += capacity[i];
            total_demand += demand[i];
        }
        int slack = 2 * left - total_demand;
        if (slack < 0 || 2 * left > total_capacity) return;
        if (left == 0) {
            if (emit_orbit) emit_orbit(frame.adj, 1U << size(swaps));
            else emit_swaps(frame.adj, swaps);
            return;
        }
#ifdef ROW_PACK_BOUND
        // An edge-disjoint family of active forbidden triangles needs at least
        // one omitted pair each. There are at most floor(capacity/3) of them.
        int omissions = total_capacity / 2 - left;
        if (3 * (omissions + 1) <= total_capacity / 2) {
            Bits open[limit];
            for (Bits it = live; it; it &= it - 1) open[first(it)] = available[first(it)];
            for (Bits vertices = live; vertices; vertices &= vertices - 1) {
                int i = first(vertices);
                Bits rest = vertices & (vertices - 1);
                for (Bits neighbors = open[i] & rest; neighbors; neighbors &= neighbors - 1) {
                    int j = first(neighbors);
                    if (!(open[i] & vertex(j))) continue;
                    Bits third = rest & open[i] & open[j] & triples[n*i+j];
                    if (!third) continue;
                    int k = first(third);
                    open[i] &= ~(vertex(j) | vertex(k));
                    open[j] &= ~(vertex(i) | vertex(k));
                    open[k] &= ~(vertex(i) | vertex(j));
                    if (--omissions < 0) return;
                }
            }
        }
#endif

        int row = -1, best = 100000;
        for (Bits it = live; it; it &= it - 1) {
            int i = first(it);
            int free = capacity[i] - size(tight & available[i]);
            int score = 3 * free + std::min(free, 2 * (capacity[i] - demand[i]));
            if (score < best) { best = score; row = i; }
        }
        if (row < 0) return;
        const Bits row_bit = vertex(row);
        const Bits must = available[row] & tight;
        const Bits maybe = available[row] ^ must;
        const int lo = std::max(demand[row], left - (total_capacity / 2 - capacity[row]));
        const int hi = std::min({left, capacity[row], demand[row] + slack});
        const Bits* row_triples = triples + n * row;
#ifdef ROW_TWINS
        Bits exchangeable = 0;
        for (int i = 0; i < twin_count; ++i) {
            const auto [a,b] = twins[i];
            const Bits both = vertex(a) | vertex(b);
            if ((maybe & both) == both && frame.adj[a] == frame.adj[b])
                exchangeable |= vertex(i);
        }
#endif
        for (Bits subset = maybe;;subset = (subset - 1) & maybe) {
            const Bits chosen = must | subset;
            const int deg = size(chosen);
            if (lo <= deg && deg <= hi
#ifdef ROW_PACK_BOUND
                    && deg + size(chosen & zero_demand) <= demand[row] + slack
#endif
                ) {
                // Every edge jk in chosen with parent triple row,j,k is
                // unavailable. The feasibility test before copying is exact
                // as a necessary vertex bound and removes no valid output.
                bool feasible = true;
                Bits child_swaps = swaps;
#ifdef ROW_TWINS
                // A disjoint pair of parent twins with identical adjacency
                // to every already-decided row can be swapped at this node.
                // Only its first asymmetric row needs normalizing. The two
                // labelled completions are distinguished by that row forever.
                for (Bits it = exchangeable; it; it &= it - 1) {
                    const int i = first(it);
                    const auto [a,b] = twins[i];
                    const Bits chosen_a = chosen & vertex(a), chosen_b = chosen & vertex(b);
                    if (!chosen_a && chosen_b) { feasible = false; break; }
                    if (chosen_a && !chosen_b) child_swaps |= vertex(i);
                }
#endif
#ifdef ROW_PACK_BOUND
                int lost_twice = 0;
                int loss_budget = 2 * (total_capacity / 2 - capacity[row] - left + deg);
#endif
                for (Bits it = feasible ? chosen : 0; it; it &= it - 1) {
                    int j = first(it);
                    int lost = size(chosen & available[j] & row_triples[j]);
                    if (lost > capacity[j] - demand[j]) { feasible = false; break; }
#ifdef ROW_PACK_BOUND
                    lost_twice += lost;
                    if (lost_twice > loss_budget) { feasible = false; break; }
#endif
                }
                if (feasible) {
                    Frame child = frame;
                    child.adj[row] |= chosen;
                    for (Bits it = chosen; it; it &= it - 1) {
                        int j = first(it);
                        child.adj[j] |= row_bit;
                        child.forbidden[j] |= chosen & row_triples[j];
                    }
                    walk(live ^ row_bit, left - deg, child, child_swaps);
                }
            }
            if (subset == 0) break;
        }
    }
};
} // namespace

extern "C" __declspec(dllexport) void links(int n, int target, const int* mins,
                                            const Bits* triangles, Emit emit) {
    if (n < 0 || n > limit || target < 0 || target > n * (n - 1) / 2) return;
    Search search{mins, triangles, n, emit, nullptr};
#ifdef ROW_TWINS
    search.detect_twins();
#endif
    search.walk(vertex(n) - 1, target, Frame{}, 0);
}

// Each callback covers exactly multiplicity labelled links. The associated
// extensions are isomorphic by explicit disjoint parent-twin transpositions.
extern "C" __declspec(dllexport) void links_orbits(int n, int target, const int* mins,
                                                   const Bits* triangles, EmitOrbit emit) {
    if (n < 0 || n > limit || target < 0 || target > n * (n - 1) / 2) return;
    Search search{mins, triangles, n, nullptr, emit};
#ifdef ROW_TWINS
    search.detect_twins();
#endif
    search.walk(vertex(n) - 1, target, Frame{}, 0);
}
