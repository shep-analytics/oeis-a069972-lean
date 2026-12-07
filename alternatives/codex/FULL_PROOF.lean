import Mathlib
open PowerSeries
namespace OEIS69972

/-- a(n) = sum of the divisors d of 2n such that d+1 also divides 2n. -/
def a (n : ℕ) : ℕ := ∑ d ∈ (2 * n).divisors.filter (fun d => (d + 1) ∣ 2 * n), d

theorem coeff_inv_one_sub_pow (m e : ℕ) (hm : 0 < m) :
    PowerSeries.coeff e ((1 - (PowerSeries.X : ℚ⟦X⟧)^m)⁻¹) =
      if m ∣ e then 1 else 0 := by
  let f : ℚ⟦X⟧ := PowerSeries.mk (fun i => if m ∣ i then 1 else 0)
  have hf : (1 - (X : ℚ⟦X⟧)^m)⁻¹ = f := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp [hm.ne'])).2
    rw [mul_comm, sub_mul, one_mul]
    ext i
    simp only [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
      f, PowerSeries.coeff_mk]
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

theorem coeff_X_pow_mul_inv_one_sub_pow (m e a : ℕ) (hm : 0 < m) :
    PowerSeries.coeff e ((X : ℚ⟦X⟧)^a * (1 - (X : ℚ⟦X⟧)^m)⁻¹) =
      if a ≤ e ∧ m ∣ (e - a) then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow_mul', coeff_inv_one_sub_pow m (e-a) hm]
  split_ifs <;> simp_all


/-- Positive-degree coefficients of a shifted geometric series. -/
theorem coeff_weighted_geom (m n k : ℕ) (hm : 0 < m) (hn : 1 ≤ n) :
    PowerSeries.coeff n ((k : ℚ⟦X⟧) * (X : ℚ⟦X⟧)^m *
      (1 - (X : ℚ⟦X⟧)^m)⁻¹) = if m ∣ n then (k : ℚ) else 0 := by
  rw [mul_assoc, PowerSeries.coeff_natCast_mul,
    coeff_X_pow_mul_inv_one_sub_pow m n m hm]
  have hiff : (m ≤ n ∧ m ∣ n - m) ↔ m ∣ n := by
    constructor
    · rintro ⟨hle, hd⟩
      exact (Nat.dvd_sub_iff_left hle (dvd_refl m)).mp hd
    · intro hd
      have hle := Nat.le_of_dvd hn hd
      exact ⟨hle, (Nat.dvd_sub_iff_left hle (dvd_refl m)).mpr hd⟩
  simp only [hiff]
  split_ifs <;> simp

theorem triangular_pos (k : ℕ) (hk : 1 ≤ k) : 0 < k * (k + 1) / 2 := by
  have : 2 ≤ k * (k + 1) := by nlinarith
  omega

/-- L2: the coefficient contributed by the kth summand. -/
theorem coeff_triangular_summand (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    PowerSeries.coeff n ((k : ℚ⟦X⟧) * (X : ℚ⟦X⟧)^(k * (k + 1) / 2) *
      (1 - (X : ℚ⟦X⟧)^(k * (k + 1) / 2))⁻¹) =
    if k * (k + 1) / 2 ∣ n then (k : ℚ) else 0 :=
  coeff_weighted_geom _ n k (triangular_pos k hk) hn

/-- L2': the coefficient of any finite truncation at positive degree. -/
theorem coeff_sum (N n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (∑ k ∈ Finset.Icc 1 N,
      (k : ℚ⟦X⟧) * (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
      (1 - (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2))⁻¹) =
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k * (k + 1) / 2 ∣ n), (k : ℚ) := by
  classical
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  exact coeff_triangular_summand k n (Finset.mem_Icc.mp hk).1 hn


theorem triangular_twice (k : ℕ) : k * (k+1) / 2 * 2 = k * (k+1) := by
  exact Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)

theorem triangular_dvd_iff (k n : ℕ) :
    k * (k+1) / 2 ∣ n ↔ k ∣ 2*n ∧ k+1 ∣ 2*n := by
  have hc : Nat.Coprime k (k+1) := by simp
  have ht := triangular_twice k
  constructor
  · rintro ⟨j, hj⟩
    have hp : k*(k+1) ∣ 2*n := by
      refine ⟨j, ?_⟩
      nlinarith [ht]
    exact ⟨dvd_trans (dvd_mul_right k (k+1)) hp,
      dvd_trans (dvd_mul_left (k+1) k) hp⟩
  · intro h
    obtain ⟨j, hj⟩ := hc.mul_dvd_of_dvd_of_dvd h.1 h.2
    refine ⟨j, ?_⟩
    nlinarith [ht]

theorem index_sets_eq (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    (Finset.Icc 1 N).filter (fun k => k*(k+1)/2 ∣ n) =
      (2*n).divisors.filter (fun k => k+1 ∣ 2*n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hk, hkN⟩, hd⟩
    obtain ⟨h1, h2⟩ := (triangular_dvd_iff k n).mp hd
    exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨hd, hne⟩, hd'⟩
    have hk : 1 ≤ k := by
      by_contra hh
      have hz : k = 0 := by omega
      subst k
      simp at hd
      omega
    have ht : k*(k+1)/2 ∣ n := (triangular_dvd_iff k n).mpr ⟨hd, hd'⟩
    have hle := Nat.le_of_dvd hn ht
    have hprod := triangular_twice k
    have hkn : k ≤ n := by nlinarith
    exact ⟨⟨hk, hkn.trans hnN⟩, ht⟩

theorem full_result : ∀ N n : ℕ, 1 ≤ n → n ≤ N →
    PowerSeries.coeff n (∑ k ∈ Finset.Icc 1 N,
      (k : ℚ⟦X⟧) * (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) * (1 - (X : ℚ⟦X⟧) ^ (k * (k + 1) / 2))⁻¹) = (a n : ℚ) := by
  intro N n hn hnN
  rw [coeff_sum N n hn, index_sets_eq N n hn hnN]
  simp [a]

end OEIS69972
