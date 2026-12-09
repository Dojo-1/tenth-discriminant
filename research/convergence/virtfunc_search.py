"""Guarded virtual functions for the UP -> real-zero bound search.

All pruning is rational and directed. UP and the completed-L identity are
paper-level dependencies, NOT proved by this search. The u grid is finite.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappush, heappop
from time import perf_counter
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must remain enabled")

Q = 1 << 64
CONTRACT = "UP:UNIFORM_PROFILE.md:2-5@28a1c11e; completed-L Hadamard; u<=1/4"


def ceil(a):
    return -(-a.numerator // a.denominator)


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        assert isinstance(self.lo, F) and isinstance(self.hi, F) and self.lo <= self.hi

    @staticmethod
    def point(a):
        assert isinstance(a, (int, F))
        return Interval(F(a), F(a))


def unit_log(a, b):
    """Fixed-point atanh enclosure for log((b+a)/(b-a)), 0<=a/b<=1/3."""
    assert 0 <= 3*a <= b
    lo, hi = Q*a//b, -(-Q*a//b)
    l2, h2 = lo*lo//Q, -(-hi*hi//Q)
    x, y, L, H = lo, hi, 0, 0
    for k in range(24):
        d = 2*k+1
        L += 2*(x//d)
        H += 2*(-(-y//d))
        x, y = x*l2//Q, -(-y*h2//Q)
    return L, H+3*y


LOG2 = unit_log(1, 3)


@lru_cache(maxsize=None)
def log_int(n):
    assert isinstance(n, int) and n >= 1
    k = n.bit_length()-1
    b = 1 << k
    l, h = unit_log(n-b, n+b)
    return Interval(F(l+k*LOG2[0], Q), F(h+k*LOG2[1], Q))


def cost(A, t, k):
    """A/k+2 log k+t/(k+1), A,t>=0, k integer >=4."""
    assert A.lo >= 0 and t.lo >= 0 and isinstance(k,int) and k >= 4
    z = log_int(k)
    return Interval(A.lo/k+2*z.lo+t.lo/(k+1), A.hi/k+2*z.hi+t.hi/(k+1))


def derivative_sign(A, t, k):
    """k times the derivative of the real extension of cost."""
    assert A.lo >= 0 and t.lo >= 0 and isinstance(k,int) and k >= 4
    b = F(k, (k+1)**2)
    return Interval(2-A.hi/k-t.hi*b, 2-A.lo/k-t.lo*b)


@dataclass(frozen=True)
class KReceipt:
    A: Interval
    t: Interval
    cap: int
    global_domain: bool
    left: int
    right: int
    witness: int
    optimum: Interval
    witness_cost: Interval
    cost_calls: int
    sign_calls: int


def search_k(A, t, cap=None):
    """Bracket ALL integer minimizers for every input in the intervals."""
    assert A.lo >= 0 and t.lo >= 0
    global_domain = cap is None
    if cap is None:
        cap = max(4, ceil((A.hi+t.hi)/2))
    assert isinstance(cap, int) and cap >= 4
    calls = 0

    def first_nonnegative(which):
        nonlocal calls
        lo, hi = 3, cap+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            z = derivative_sign(A, t, mid)
            calls += 1
            if getattr(z, which) >= 0:
                hi = mid
            else:
                lo = mid
        return hi

    left = max(4, first_nonnegative('hi')-1)
    right = min(cap, first_nonnegative('lo'))
    assert 4 <= left <= right <= cap
    # These are standalone proof obligations for the omitted integer tails.
    if left > 4:
        assert derivative_sign(A, t, left).hi < 0
    if right < cap or global_domain:
        assert derivative_sign(A, t, right).lo >= 0
    # If global and right==cap, the auto-cap still has nonnegative derivative.
    vals = [(k, cost(A, t, k)) for k in range(left, right+1)]
    k, v = min(vals, key=lambda kv: (kv[1].hi, kv[0]))
    z = Interval(min(w.lo for _, w in vals), v.hi)
    return KReceipt(A, t, cap, global_domain, left, right, k, z, v, len(vals), calls)


def verify_k(r):
    """Replay a receipt without its binary search; trust no cached values."""
    A,t = r.A,r.t
    assert A.lo >= 0 and t.lo >= 0
    assert 4 <= r.left <= r.witness <= r.right <= r.cap
    if r.global_domain:
        assert r.cap == max(4, ceil((A.hi+t.hi)/2))
    if r.left > 4:
        assert derivative_sign(A,t,r.left).hi < 0
    if r.right < r.cap or r.global_domain:
        assert derivative_sign(A,t,r.right).lo >= 0
    vals = [(k,cost(A,t,k)) for k in range(r.left,r.right+1)]
    k,v = min(vals,key=lambda kv:(kv[1].hi,kv[0]))
    assert r.witness == k and r.witness_cost == v
    assert r.optimum == Interval(min(w.lo for _,w in vals),v.hi)
    assert r.cost_calls == len(vals)
    return True


@dataclass(frozen=True)
class ProfileReceipt:
    q: int
    x: int
    k: KReceipt
    bound: Interval
    contract: str = CONTRACT


def search_profile(q, x):
    """Best UP lower formula at integer x>=1, conditional on its field scope."""
    assert isinstance(q,int) and q >= 3 and isinstance(x,int) and x >= 1
    t,lx = log_int(q),log_int(x)
    r = search_k(Interval(2*lx.lo,2*lx.hi),t)
    b = Interval(-t.hi/2-16-r.witness_cost.hi,-t.lo/2-16-r.optimum.lo)
    return ProfileReceipt(q,x,r,b)


def verify_profile(r):
    assert r.contract == CONTRACT and r.q >= 3 and r.x >= 1
    t,lx = log_int(r.q),log_int(r.x)
    k = r.k
    assert k.global_domain and k.t == t and k.A == Interval(2*lx.lo,2*lx.hi)
    assert verify_k(k)
    assert r.bound == Interval(-t.hi/2-16-k.witness_cost.hi,-t.lo/2-16-k.optimum.lo)
    return True


def gap_interval(t, u, receipt):
    """Range for best derived gap at u; lower from a feasible K witness."""
    assert t.lo > 1 and isinstance(u,F) and 0 < u <= F(1,4)
    assert receipt.t == t and receipt.A == Interval.point(2/u) and receipt.global_domain
    l = t.lo/(t.hi+receipt.witness_cost.hi+20)-t.hi*u
    h = t.hi/(t.lo+receipt.optimum.lo+20)-t.lo*u
    return Interval(l, h)


@dataclass(frozen=True)
class GridReceipt:
    t: Interval
    denominator: int
    index: int
    u: F
    k: int
    maximum: Interval
    evaluated: int
    grid_size: int
    cost_calls: int
    sign_calls: int
    pruned_regions: int
    evaluations: tuple
    prunes: tuple
    contract: str = CONTRACT


def search_grid(t, denominator, count, prune=True):
    """Maximize the derived gap over u=i/denominator, 1<=i<=count.

    This is not a continuous global optimization or a zero computation.
    """
    assert t.lo > 1 and isinstance(denominator,int) and denominator > 0
    assert isinstance(count,int) and 1 <= count <= denominator//4
    cache = {}
    best = None
    rejected = []

    def evaluate(i):
        nonlocal best
        if i not in cache:
            u = F(i, denominator)
            r = search_k(Interval.point(2/u), t)
            v = gap_interval(t, u, r)
            cache[i] = (r, v)
            if best is None or (v.lo, -i) > (cache[best][1].lo, -best):
                best = i
        return cache[i]

    if not prune:
        for i in range(1, count+1):
            evaluate(i)
    else:
        queue = []
        evaluate(1)
        evaluate((count+1)//2)

        def offer(a, b):
            r, _ = evaluate(b)
            # min_k cost(2/u,t,k) is nonincreasing in u.
            # Thus even a not-yet-evaluated grid point in [a,b] obeys this cap.
            upper = t.hi/(t.lo+r.optimum.lo+20)-t.lo*F(a, denominator)
            if upper < cache[best][1].lo:
                rejected.append((a,b,upper))
            elif a < b:
                heappush(queue, (-upper, a, b))

        offer(1, count)
        while queue:
            neg_upper, a, b = heappop(queue)
            if -neg_upper < cache[best][1].lo:
                rejected.append((a,b,-neg_upper))
                continue
            m = (a+b)//2
            offer(a, m)
            offer(m+1, b)
    r, v = cache[best]
    hi = max(w.hi for _, w in cache.values())
    return GridReceipt(t, denominator, best, F(best, denominator), r.witness, Interval(v.lo, hi),
                       len(cache), count, sum(r.cost_calls for r,w in cache.values()),
                       sum(r.sign_calls for r,w in cache.values()), len(rejected),
                       tuple((i,r) for i,(r,w) in sorted(cache.items())), tuple(rejected))


def verify_grid(r):
    """Replay discarded boxes and prove coverage, without repeating the search."""
    t,den,n = r.t,r.denominator,r.grid_size
    assert r.contract == CONTRACT and t.lo > 1 and 1 <= n <= den//4
    records = dict(r.evaluations)
    assert len(records) == len(r.evaluations) == r.evaluated and records
    gaps = {}
    coverage = []
    for i,k in records.items():
        assert 1 <= i <= n and verify_k(k)
        gaps[i] = gap_interval(t,F(i,den),k)
        coverage.append((i,i))
    best = max(gaps,key=lambda i:(gaps[i].lo,-i))
    assert r.index == best and r.u == F(best,den) and r.k == records[best].witness
    assert r.maximum == Interval(gaps[best].lo,max(w.hi for w in gaps.values()))
    assert r.pruned_regions == len(r.prunes)
    for a,b,upper in r.prunes:
        assert 1 <= a <= b <= n and b in records
        v = t.hi/(t.lo+records[b].optimum.lo+20)-t.lo*F(a,den)
        assert v == upper and upper < r.maximum.lo
        coverage.append((a,b))
    end = 0
    for a,b in sorted(coverage):
        assert a <= end+1, "uncovered search interval"
        end = max(end,b)
    assert end == n
    return True


def target_status(r, target):
    """A 3-way decision about the derived formula, never about actual zeros."""
    assert isinstance(target,F) and verify_grid(r)
    if r.maximum.lo >= target:return 'CONDITIONAL_WITNESS'
    if r.maximum.hi < target:return 'UNREACHABLE_ON_GRID'
    return 'UNRESOLVED'


def encloses_overlap(a,b):
    return max(a.lo,b.lo) <= min(a.hi,b.hi)


def controls():
    # Known answer and negative guards; do not widen log(1) into a negative cost.
    z = log_int(2)
    exact_prefix = F(693147180559945309417232121458176568, 10**36)
    assert z.lo <= exact_prefix and exact_prefix+F(1,10**36) <= z.hi
    for A,t in ((Interval.point(-1),Interval.point(1)),(Interval.point(1),Interval.point(-1))):
        try:
            search_k(A,t)
        except AssertionError:
            pass
        else:
            raise AssertionError('negative parameter admitted')
    rng = Random(331)
    checks = 0
    for _ in range(300):
        a, t, cap = F(rng.randrange(0,2000),7), F(rng.randrange(0,1200),11), rng.randrange(4,250)
        A,T = Interval.point(a),Interval.point(t)
        r = search_k(A,T,cap)
        exhaustive = [(k,cost(A,T,k)) for k in range(4,cap+1)]
        reference = Interval(min(v.lo for k,v in exhaustive),min(v.hi for k,v in exhaustive))
        assert verify_k(r) and encloses_overlap(reference,r.optimum)
        assert all(r.left<=k<=r.right or v.lo>=r.witness_cost.hi for k,v in exhaustive)
        checks += 1
    # Wide input intervals must retain uncertain roots, not silently choose a midpoint.
    A,T=Interval(F(1),F(300)),Interval(F(0),F(100))
    r=search_k(A,T)
    for a in (A.lo,A.hi):
        for t in (T.lo,T.hi):
            rr=search_k(Interval.point(a),Interval.point(t),r.cap)
            assert r.left<=rr.witness<=r.right
    # Rational, independently enumerated monotonic derivative differences.
    signs=0
    for a in (0,1,7,100):
        for t in (0,1,7,100):
            for k in range(4,40):
                u=derivative_sign(Interval.point(a),Interval.point(t),k).lo
                v=derivative_sign(Interval.point(a),Interval.point(t),k+1).lo
                assert v-u==F(a,k*(k+1))+F(t*(k*(k+1)-1),(k+1)**2*(k+2)**2)>=0
                signs+=1
    for t,den,n in ((20,400000,96),(100,10000000,128),(1000,1000000000,256)):
        T=Interval.point(t)
        a=search_grid(T,den,n);b=search_grid(T,den,n,False)
        assert verify_grid(a) and verify_grid(b)
        assert encloses_overlap(a.maximum,b.maximum) and a.maximum.lo==b.maximum.lo
    # Attack the transport and replay API, not only the search implementation.
    T=Interval.point(1000);a=search_grid(T,1000000000,256)
    bad = [replace(a,contract='wrong proof'),replace(a,pruned_regions=0,prunes=())]
    if a.prunes:
        x,y,v=a.prunes[0]
        bad.append(replace(a,prunes=((x,y,v-1),)+a.prunes[1:]))
    for r in bad:
        try:verify_grid(r)
        except AssertionError:pass
        else:raise AssertionError('forged grid receipt accepted')
    try:gap_interval(Interval.point(1001),a.u,dict(a.evaluations)[a.index])
    except AssertionError:pass
    else:raise AssertionError('cross-input receipt accepted')
    for q in (3,163,1000000000):
        for x in (1,100,10**100):
            assert verify_profile(search_profile(q,x))
    assert target_status(a,F(0)) == 'CONDITIONAL_WITNESS'
    assert target_status(a,F(2)) == 'UNREACHABLE_ON_GRID'
    print('PASS:',checks,'exhaustive K controls;',signs,'derivative identities; 9 profile receipts; interval, guard, tamper controls; 3 grid oracles')


def main():
    controls()
    A,T=Interval.point(20000),Interval.point(10000)
    log_int.cache_clear();start=perf_counter();r=search_k(A,T);fast=perf_counter()-start
    log_int.cache_clear();start=perf_counter();v=[cost(A,T,k) for k in range(4,r.cap+1)];slow=perf_counter()-start
    ref=Interval(min(x.lo for x in v),min(x.hi for x in v))
    assert verify_k(r) and encloses_overlap(ref,r.optimum)
    print('K benchmark:', 'domain',r.cap-3,'bracket',r.left,r.right,'witness',r.witness,'cost calls',r.cost_calls,'sign calls',r.sign_calls,'fast_s',round(fast,6),'exhaustive_s',round(slow,6))
    T=Interval.point(1000);den,n=1000000000,4096
    log_int.cache_clear();start=perf_counter();a=search_grid(T,den,n);fast=perf_counter()-start
    log_int.cache_clear();start=perf_counter();b=search_grid(T,den,n,False);slow=perf_counter()-start
    log_int.cache_clear();start=perf_counter();assert verify_grid(a);replay=perf_counter()-start
    assert verify_grid(b) and a.maximum.lo==b.maximum.lo and encloses_overlap(a.maximum,b.maximum)
    print('grid benchmark:', 't',1000,'domain',n,'evaluated',a.evaluated,'pruned regions',a.pruned_regions,'K cost calls',a.cost_calls,'vs',b.cost_calls,'sign calls',a.sign_calls,'vs',b.sign_calls,'u',a.u,'K',a.k,'fast_s',round(fast,6),'exhaustive_s',round(slow,6))
    print('pruning replay seconds',round(replay,6))
    print('gap interval for finite grid maximum:',float(a.maximum.lo),float(a.maximum.hi),'(display rounded; exact Fraction endpoints retained)')
    print('target 19/20:',target_status(a,F(19,20)), 'target 24/25:',target_status(a,F(24,25)))
    print('PASS: conditional finite search only; no promotion of UP or actual zero claim')


if __name__=='__main__':
    import sys
    if sys.flags.optimize:
        raise RuntimeError('Assertions must remain enabled')
    main()
