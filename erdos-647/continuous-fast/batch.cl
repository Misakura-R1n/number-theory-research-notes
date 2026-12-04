inline uint reduce32(uint x, uint p, uint inverse) {
    uint r = x - mul_hi(x, inverse) * p;
    return r >= p ? r - p : r;
}

__kernel void lane_tables(__global const uint4 *meta, __global const uint *inv32step,
                          __global const uint2 *origins, uint dense, uint fine,
                          __global uint *phases, __global uint *intercepts) {
    const uint i = get_global_id(0), row = get_global_id(1);
    if (i >= dense + fine) return;
    const uint4 p = meta[i];
    const uint2 d = origins[row];
    const uint base = reduce32(d.y * p.z + reduce32(d.x, p.x, p.y) + p.w, p.x, p.y);
    if (i < dense)
        phases[row * dense + i] = reduce32(base * inv32step[i], p.x, p.y);
    else
        intercepts[row * fine + i - dense] = base;
}

__kernel void coarse2d(__global const uint4 *primes, __global const uint *masks,
                       __global const uint *phases, uint num, uint rows, uint words,
                       uint baseword, __global const uint *lengths, uint capacity,
                       __global uint *count, __global uint2 *out) {
    const uint word = get_global_id(0), row = get_global_id(1);
    if (word >= words || row >= rows || (word << 5) >= lengths[row]) return;
    uint bits = ~0U;
    for (uint i = 0; i < num && bits; ++i) {
        const uint4 p = primes[i];
        uint w = reduce32(baseword + word, p.x, p.y) + phases[row * num + i];
        if (w >= p.x) w -= p.x;
        bits &= masks[p.z + w];
    }
    const uint remaining = lengths[row] - (word << 5);
    if (remaining < 32) bits &= (1U << remaining) - 1;
    while (bits) {
        uint bit = 31 - clz(bits & -bits);
        bits &= bits - 1;
        uint index = atomic_inc(count);
        if (index < capacity) out[index] = (uint2)(row, (word << 5) + bit);
    }
}

__kernel void fine2d(__global const uint4 *primes, __global const uint *intercepts,
                     uint num, uint wanted, uint baseword, __global const uint2 *src,
                     uint size, uint limit, __global uint *count, __global uint2 *out) {
    const uint index = get_global_id(0);
    if (index >= size) return;
    const uint2 id = src[index];
    __global const uint *bias = intercepts + id.x * num;
    for (uint i = 0; i < num; ++i) {
        const uint4 p = primes[i];
        const uint start = reduce32(baseword, p.x, p.y) << 5;
        const uint coordinate = reduce32(start + reduce32(id.y, p.x, p.y), p.x, p.y);
        const uint residue = reduce32(bias[i] + p.z * coordinate, p.x, p.y);
        if (residue < 32 && ((wanted >> residue) & 1U)) return;
    }
    const uint n = atomic_inc(count);
    if (n < limit) out[n] = id;
}
