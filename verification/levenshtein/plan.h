// Development microbenchmark on exposed synthetic data, not a release gate.
// All kernels see the same byte arrays, dirty scratch and word order. Hard
// gate: every result (including all pair indices) agrees. Timing is descriptive:
// >=5% lower paired median time = improvement; +/-5% = inconclusive.
// Single calls include mask/row setup, not allocation. Batches include both.
// Upstream Friction: none
#define SEED 0x8a1cd4afu
#define SAMPLES 31
#define GUARD_CASES 6000
#define WORDS 64
static const unsigned shapes[][2] = {
    {6,7}, {16,20}, {32,32}, {63,64}, {64,64}, {65,80}, {128,128}, {256,256}, {16,32768}
};
