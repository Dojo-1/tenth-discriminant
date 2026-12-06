"""Exact controls for the maximal-order character and original Gram prime gate."""

from collections import Counter
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import json
import sys

RESEARCH = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(RESEARCH / lane) for lane in ("phase402_genus", "phase381")]
from genus_cone import (
    PI_HI, check, chi, class_lower, forms, genus_factors, l_interval, norm_count,
    power, represented_coprime, signed_fundamental,
)
from sieve_source_mirror import BASE_PRIMES, NINE_RADICANDS, source_candidate


def prime_divisors(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def prime_discriminants(D):
    """Factor a signed fundamental discriminant into coprime local conductors."""
    if not signed_fundamental(D):
        raise ValueError(f"expected a fundamental discriminant, got {D}")
    factors = tuple(p if p % 4 == 1 else -p for p in prime_divisors(abs(D)) if p != 2)
    even = D // prod(factors)
    check(even in (1, -4, 8, -8), ("2-primary discriminant", D, even))
    return factors if even == 1 else (*factors, even)


def local_character(factor, n):
    if factor % 2:
        p = abs(factor)
        euler = pow(n % p, (p - 1) // 2, p)
        return -1 if euler == p - 1 else euler
    if n % 2 == 0:
        return 0
    chi4 = 1 if n % 4 == 1 else -1
    chi8 = 1 if n % 8 in (1, 7) else -1
    return {-4: chi4, 8: chi8, -8: chi4 * chi8}[factor]


def crt_character(factors, n):
    return prod(local_character(factor, n) for factor in factors)


def order_polynomial_root_count(D, p):
    b = D % 2
    c = (b - D) // 4
    return sum((r * r - b * r + c) % p == 0 for r in range(p))


def conductor_witnesses(D, period):
    """For each p|q find units congruent modulo q/p with different values."""
    q = -D
    for p in prime_divisors(q):
        stride = q // p
        witness = next(
            (n for n in range(1, q) if n % stride == 1 % stride and period[n] == -1),
            None,
        )
        check(witness is not None, ("missing conductor witness", D, p))
        check(gcd(witness, q) == 1 and period[1] == 1, ("nonunit witness", D, p))
        yield witness


def run(limit=1000):
    counts = Counter()
    genus_sizes = Counter()
    for d in range(3, limit + 1):
        D = -d
        if not signed_fundamental(D):
            continue
        factors = prime_discriminants(D)
        period = tuple(crt_character(factors, n) for n in range(d))
        check(period[-1] == -1 and sum(period) == 0, ("odd nonprincipal", D))
        counts["conductor_witnesses"] += len(tuple(conductor_witnesses(D, period)))
        for n in range(1, d + 1):
            check(period[n % d] == chi(D, n), ("Kronecker comparison", D, n))
            check((period[n % d] == 0) == (gcd(n, d) != 1), ("unit support", D, n))
            counts["character_values"] += 1

        # These intervals use the independently cross-checked Kronecker evaluator.
        check(l_interval(D, Fraction(1))[0] > 0, ("positive L(1)", D))
        counts["positive_L_one"] += 1
        counts["negative_L_half"] += l_interval(D, Fraction(1, 2))[1] < 0

        qs = forms(d)
        genus_size = 2 ** (len(factors) - 1)
        check(len(qs) % genus_size == 0, ("genus class number divisor", D))
        genus_sizes[genus_size] += 1
        decompositions = genus_factors(d)
        check(len(decompositions) == genus_size - 1, ("genus decompositions", D))
        signatures = [
            tuple(chi(u, represented_coprime(form, d)) for u, _ in decompositions)
            for form in qs
        ]
        check(
            sorted(Counter(signatures).values()) == [len(qs) // genus_size] * genus_size,
            ("balanced genus signatures", D),
        )
        units = {3: 6, 4: 4}.get(d, 2)
        principal_signature = (1,) * len(decompositions)
        ray_norms = {principal_signature: 1}
        for p in (2, *BASE_PRIMES, 29, 31):
            value = period[p % d]
            check(order_polynomial_root_count(D, p) == 1 + value, ("order roots", D, p))
            counts["order_prime_gates"] += 1
            by_class = []
            for form in qs:
                reps = norm_count(form, p)
                check(reps % units == 0, ("unit orbit", D, form, p))
                by_class.append(reps // units)
            check(sum(by_class) == 1 + value, ("ideal counts", D, p))
            counts["ideal_prime_counts"] += 1
            if value == 1:
                # The two inverse prime classes have the same real genus signs.
                signature = tuple(chi(u, p) for u, _ in decompositions)
                check(all(abs(c) == 1 for c in signature), ("split prime signature", D, p))
                check(
                    all(row == signature for row, n in zip(signatures, by_class) if n),
                    ("split prime class identity", D, p),
                )
                ray_norms.setdefault(signature, p)
            for i, (u, v) in enumerate(decompositions):
                weight = sum(a * row[i] for a, row in zip(by_class, signatures))
                check(weight == chi(u, p) + chi(v, p), ("genus Hecke eigenvalue", D, p, u, v))
                counts["genus_hecke_eigenvalues"] += 1
        if d > 4:
            s = Fraction(7, 8)
            unselected = -PI_HI * power(d, -s / 2)[1] / (s * (1 - s))
            baseline = class_lower(d, 1, s) + (len(qs) - 1) * unselected
            increment = sum(class_lower(d, n, s) - unselected for n in ray_norms.values() if n != 1)
            check(increment >= 0, ("matched principal-ray baseline", D))
            counts["extra_genus_rays"] += len(ray_norms) - 1
            counts["improved_principal_ray_floor"] += increment > 0
            counts["new_positive_ray_floor"] += baseline <= 0 < baseline + increment
        counts["fields"] += 1

    def sieve_candidate(d):
        if d in (1, 2, 3, 7):
            return True
        return d % 8 == 3 and all(
            4 * p > d or order_polynomial_root_count(-d, p) == 0 for p in BASE_PRIMES
        )

    for d in range(20_000):
        check(sieve_candidate(d) == source_candidate(d), ("sieve source guard", d))
    check(tuple(d for d in range(653) if sieve_candidate(d)) == NINE_RADICANDS, "finite certificate")
    check(sieve_candidate(10987) and order_polynomial_root_count(-10987, 29) == 2, "range control")
    check(order_polynomial_root_count(-15, 3) == 1, "ramified must not pass as inert")
    check(order_polynomial_root_count(-20, 2) == 1, "even discriminant prime")
    try:
        prime_discriminants(-36)
    except ValueError:
        pass
    else:
        raise AssertionError("nonmaximal order accepted as a field discriminant")
    return {"limit": limit, "counts": dict(counts), "genus_sizes": dict(sorted(genus_sizes.items())),
            "sieve_inputs": 20_000, "sieve_certificate_range": [0, 653]}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
