import Mathlib
import Statement

/-! OEIS A069972, Arndt's generating function. `a` is imported from
`Statement.lean`. This is the Claude formalization, chosen as the primary
file; a second formalization by Codex is in `alternatives/codex/`.

The identity is `theorem main`: for `1 ≤ n ≤ N`, the coefficient of `x^n`
in `∑_{k=1}^N k * x^{T(k)} / (1 - x^{T(k)})` equals `a n`. -/

open PowerSeries
namespace OEIS69972

/-- L1: coefficients of the geometric series `(1 - X^m)⁻¹`. -/
theorem L1_coeff_inv_one_sub_pow (m e : ℕ) (hm : 0 < m) :
    coeff e ((1 - (X : ℚ⟦X⟧) ^ m)⁻¹) = if m ∣ e then 1 else 0 := by
  have hf : (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ = PowerSeries.mk (fun i => if m ∣ i then (1 : ℚ) else 0) := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp [hm.ne'])).2
    rw [mul_comm, sub_mul, one_mul]
    ext i
    simp only [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one, PowerSeries.coeff_mk]
    by_cases hi : i = 0
    · subst i
      simp [Nat.not_le.mpr hm]
    · by_cases hmi : m ≤ i
      · have hd : m ∣ i - m ↔ m ∣ i := Nat.dvd_sub_iff_left hmi (dvd_refl m)
        simp [hmi, hd, hi]
      · have hd : ¬ m ∣ i := fun h => hmi (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h)
        simp [hmi, hd, hi]
  rw [hf]
  exact PowerSeries.coeff_mk _ _

/-- L2: coefficient of one Lambert summand `k * X^T * (1 - X^T)⁻¹` at `n ≥ 1`. -/
theorem L2_coeff_term (k T n : ℕ) (hT : 0 < T) (hn : 1 ≤ n) :
    coeff n ((k : ℚ⟦X⟧) * (X : ℚ⟦X⟧) ^ T * (1 - (X : ℚ⟦X⟧) ^ T)⁻¹)
      = if T ∣ n then (k : ℚ) else 0 := by
  have hk : (k : ℚ⟦X⟧) = C (k : ℚ) := by simp
  rw [mul_assoc, hk, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : T ≤ n
  · have hd : T ∣ n - T ↔ T ∣ n := Nat.dvd_sub_iff_left h (dvd_refl T)
    simp [h, hd, L1_coeff_inv_one_sub_pow _ _ hT]
  · have hd : ¬ T ∣ n := fun hd => h (Nat.le_of_dvd hn hd)
    simp [h, hd]

/-- Twice the `k`-th triangular number. -/
theorem two_T (k : ℕ) : k * (k + 1) / 2 * 2 = k * (k + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self k).two_dvd

/-- L3: `T(k) ∣ n` if and only if `k ∣ 2n` and `k+1 ∣ 2n`. -/
theorem L3_T_dvd_iff (k n : ℕ) :
    k * (k + 1) / 2 ∣ n ↔ k ∣ 2 * n ∧ (k + 1) ∣ 2 * n := by
  have h1 : k * (k + 1) / 2 ∣ n ↔ k * (k + 1) / 2 * 2 ∣ 2 * n := by
    rw [mul_comm _ 2]
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).symm
  rw [two_T] at h1
  rw [h1]
  constructor
  · intro h
    exact ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩
  · rintro ⟨h, h'⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp) h h'

/-- L4: the index set of the truncated series equals the divisor set of the definition. -/
theorem L4_filter_eq (N n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    (Finset.Icc 1 N).filter (fun k => k * (k + 1) / 2 ∣ n)
      = (2 * n).divisors.filter (fun d => (d + 1) ∣ 2 * n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, L3_T_dvd_iff]
  constructor
  · rintro ⟨-, h, h'⟩
    exact ⟨⟨h, by omega⟩, h'⟩
  · rintro ⟨⟨h, -⟩, h'⟩
    refine ⟨⟨?_, ?_⟩, h, h'⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h; omega
      · exact hk
    · have hle : k * (k + 1) ≤ 2 * n :=
        Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp) h h')
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · omega
      · nlinarith

/-- Arndt's generating function for A069972, exactly as intended in `Statement.lean`. -/
theorem main : ∀ N n : ℕ, 1 ≤ n → n ≤ N →
    PowerSeries.coeff n (∑ k ∈ Finset.Icc 1 N,
      (k : ℚ⟦X⟧) * (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) * (1 - (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2))⁻¹) = (a n : ℚ) := by
  intro N n hn hN
  rw [map_sum, a, ← L4_filter_eq N n hn hN, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hT : 0 < k * (k + 1) / 2 := by
    have := two_T k
    have : 0 < k * (k + 1) := by positivity
    omega
  exact L2_coeff_term k _ n hT hn

/-- Alias used in the original panel artifact `FULL_PROOF.lean`. -/
theorem full_result : ∀ N n : ℕ, 1 ≤ n → n ≤ N →
    PowerSeries.coeff n (∑ k ∈ Finset.Icc 1 N,
      (k : ℚ⟦X⟧) * (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) * (1 - (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2))⁻¹) = (a n : ℚ) :=
  main

#print axioms OEIS69972.main

end OEIS69972
