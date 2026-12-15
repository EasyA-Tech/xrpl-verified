// Bounded comparison of the two default calculateQuorum terms at release 3.5.0.
// See ValidatorList.cpp:1849-1850 at fc46e966d221aea0b78d9d3088c5c0be4151b79f.
// This file uses a transcription of the expressions. It does not link xrpld.
#include <algorithm>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>

// Mirror of roundedUnits and ceilUnits in Consensus.lean for small inputs.
// One unit is 2^-24. Round the exact product to 24 significant bits, ties to even.
std::uint64_t term(std::uint64_t n, std::uint64_t coefficient) {
    auto const product = n * coefficient;
    auto const width = std::bit_width(product);
    auto const step = std::uint64_t{1} << (width > 24 ? width - 24 : 0);
    auto const q = product / step;
    auto const r = product % step;
    auto const carry = 2 * r > step || (2 * r == step && q % 2 == 1);
    return (step * (q + carry) + 16777215) / 16777216;
}

int main() {
    using N = std::size_t;
    static_assert(std::numeric_limits<float>::is_iec559);
    static_assert(std::numeric_limits<float>::digits == 24);
    static_assert(std::numeric_limits<N>::digits >= 32);
    static_assert(0.8f * 16777216 == 13421773);
    static_assert(0.6f * 16777216 == 10066330);
    if (std::fegetround() != FE_TONEAREST) {
        std::cerr << "Requires round to nearest.\n";
        return 2;
    }
    auto q4 = [](N e) { return (e * 4 + 4) / 5; };
    auto q3 = [](N n) { return (n * 3 + 4) / 5; };
    auto quorum = [](N n, N e) {
        return static_cast<N>(
            std::max(std::ceil(e * 0.8f), std::ceil(n * 0.6f)));
    };
    N deltas4 = 0, deltas3 = 0, deltasMax = 0, pairs = 0;
    for (N n = 0; n <= 65535; ++n) {
        auto const a = static_cast<N>(std::ceil(n * 0.8f));
        auto const b = static_cast<N>(std::ceil(n * 0.6f));
        if (a != term(n, 13421773) || b != term(n, 10066330) ||
            a < q4(n) || a > q4(n)+1 || b < q3(n) || b > q3(n)+1) {
            std::cerr << "Model mismatch at " << n << '\n';
            return 1;
        }
        deltas4 += a != q4(n);
        deltas3 += b != q3(n);
    }
    for (N n = 0; n <= 1024; ++n)
        for (N e = 0; e <= n; ++e) {
            N const actual = quorum(n, e);
            if (actual != std::max(term(e, 13421773), term(n, 10066330))) {
                std::cerr << "Model mismatch at " << n << ", " << e << '\n';
                return 1;
            }
            deltasMax += actual != std::max(q4(e), q3(n));
            ++pairs;
        }
    if (quorum(25, 18) != 16 || std::max(q4(18), q3(25)) != 15)
        return 1;
    std::cout << "PASS binary32 model: 131072 scalar comparisons, "
              << pairs << " direct pair comparisons.\n"
              << "Differences from rational ceilings: 80%=" << deltas4
              << ", 60%=" << deltas3 << ", max=" << deltasMax << ".\n"
              << "Example: original 25, effective 18, C++ 16, rational 15.\n";
}
