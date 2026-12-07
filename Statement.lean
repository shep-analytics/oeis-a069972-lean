import Mathlib
/-!
# OEIS A069972, Arndt's weighted triangular generating function

`a n` is the sum of the positive integers `d` such that both `d` and `d+1`
divide `2n`. The sequence is [OEIS A069972](https://oeis.org/A069972),
offset 1.

Joerg Arndt conjectured, on Jan 30 2011, that the ordinary generating
function is

```text
Sum_{k ≥ 1} k * x^(k(k+1)/2) / (1 - x^(k(k+1)/2)).
```

The identity is proved coefficientwise in `Proof.lean` as `OEIS69972.main`:
for every `N` and every `n` with `1 ≤ n ≤ N`, the coefficient of `x^n` in
the truncation of that series to `k ≤ N` equals `a n`. Truncating at
`k ≤ N` does not change the coefficient of `x^n` when `n ≤ N`, because the
`k`-th summand only involves exponents `≥ k(k+1)/2 ≥ k`.

This is an elementary Lambert-series reindexing, not a deep theorem. The
unweighted analogue — the number of such `d`, rather than their sum — is
[A007862](https://oeis.org/A007862), which already records both the
characterization `a(n) = Sum_{d|2n, d+1|2n} 1` and the generating function
`Sum_k x^{T(k)}/(1-x^{T(k)})` (Jon Perry, 2004), not marked as conjectured.
-/
namespace OEIS69972

/-- a(n) = sum of the divisors `d` of `2n` such that `d+1` also divides `2n`. -/
def a (n : ℕ) : ℕ := ∑ d ∈ (2 * n).divisors.filter (fun d => (d + 1) ∣ 2 * n), d

end OEIS69972
