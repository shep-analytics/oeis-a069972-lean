import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

/-!
# Arndt’s weighted consecutive-divisor generating function

Source: https://oeis.org/A069972

This is a proposed replacement for the official Left to Solve statement.
It defines `a n` as the OEIS sum and states Arndt’s generating function
literally, coefficientwise, rather than as an already-expanded triangular
divisor sum.

Do not prove it here: the theorem body stays `sorry`.
-/
open PowerSeries
namespace OMA.S_oeis_a069972

/-- a(n) = sum of the positive integers `d` for which `d` and `d+1` both divide `2n`. -/
def a (n : ℕ) : ℕ :=
  ∑ d ∈ (2 * n).divisors.filter (fun d => (d + 1) ∣ 2 * n), d

/-- Arndt’s generating function, coefficientwise. Truncating the sum at
`k ≤ N` is exact for the coefficient of `x^n` whenever `1 ≤ n ≤ N`. -/
theorem main : ∀ N n : ℕ, 1 ≤ n → n ≤ N →
    PowerSeries.coeff n
      (∑ k ∈ Finset.Icc 1 N,
        (k : ℚ⟦X⟧) * (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2)
          * (1 - (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2))⁻¹) = (a n : ℚ) := by
  sorry

end OMA.S_oeis_a069972
