// g++ -O3 -std=c++17 scan.cpp -o /tmp/scan && /tmp/scan
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
using I = std::int64_t;
using Wide = __int128_t;
constexpr I lo = 873600000, hi = 895745041;
Wide fourth(Wide x) { return x*x*x*x; }

// Floating point only seeds an integer root. Both inequalities are checked.
I root(I a) {
    I n = std::sqrt(double(a));
    while (n*n > a) --n;
    while ((n+1)*(n+1) <= a) ++n;
    return n;
}
int main() {
    I rho = 0, maxH = 0, peak = 0, minD = 0, minN = 0, minH = 1;
    for (I d=lo; d<hi; ++d) {
        // 0.4025 = 161/400. Both products fit signed 128 bits.
        Wide target = fourth(161)*d*d*d;
        while (fourth(400*rho) < target) ++rho;
        assert(fourth(400*(rho-1)) < target && fourth(400*rho) >= target);
        I s = d/112, n = (2*s+171)/172;
        I square = rho*rho, delta = (21*square+s-1)/s;
        assert((1LL<<29) <= d && d < (1LL<<30));
        assert(64*rho <= 17*s && 69*69*d <= square-delta && square < 70*70*d);
        // Even the bounding rectangle contains fewer than d points.
        assert(139*(2*rho+1) <= d);
        I h = 0;
        for (I y=0; y<=69; ++y) {
            I a = square-d*y*y;
            h += (y ? 4 : 2)*(root(a)-root(a-delta));
        }
        assert(h > 0 && h <= 1374);
        if (h > maxH) { maxH=h; peak=d; }
        if (!minD || n*minH < minN*h) { minD=d; minN=n; minH=h; }
    }
    std::cout << hi-lo << " cases, max H " << maxH << " at " << peak
              << ", min N/H " << minN << "/" << minH << " at " << minD << std::endl;
}

