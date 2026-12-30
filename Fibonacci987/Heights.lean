import Fibonacci987.Field
import Matveev.HeightArith

open Height Real NumberField

namespace Fib987

private lemma log_nat_small {m s : ℕ} (hm : 0 < m) (hs : m ≤ 9 * 10 ^ s) :
    0 ≤ log (m : ℝ) ∧ log (m : ℝ) ≤ 2.5 * (s + 1 : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : (m : ℝ) ≤ 10 ^ (s + 1) := by
    exact_mod_cast hs.trans (show 9 * 10 ^ s ≤ 10 ^ (s + 1) by rw [pow_succ]; omega)
  refine ⟨log_nonneg hm', (log_le_log (by linarith) hu).trans ?_⟩
  rw [log_pow]
  push_cast
  nlinarith [log10bounds.2, Nat.cast_nonneg (α := ℝ) s]

variable {K : Type} [Field K] [NumberField K]

private lemma nat_height (hD : Module.finrank ℚ K ≤ 2) {m : ℕ} (hm : 0 < m) :
    logHeight₁ (m : K) ≤ 2 * log m := by
  have hh := Matveev.logHeight₁_natCast_le (K := K) m
  rw [NumberField.totalWeight_eq_finrank] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD)
    (log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)))

lemma parameters (σ : K →+* ℝ) (p u : K) (hD : Module.finrank ℚ K ≤ 2)
    (hp : σ p = goldenRatio) (hu : σ u = √5)
    {m s : ℕ} (hm : 0 < m) (hs : m ≤ 9 * 10 ^ s) :
    let α : Fin 3 → K := ![p, 10, 9 / (u * m)]
    let A : Fin 3 → ℝ := ![1.5, 5, 12 * (s + 1 : ℝ)]
    ∀ i, logHeight₁ (α i) ≤ A i ∧ |log (σ (α i))| ≤ A i ∧ 0.16 ≤ A i := by
  intro α A i
  have h9 : 0 ≤ log 9 ∧ log 9 ≤ 2.5 := by
    exact ⟨log_nonneg (by norm_num),
      (log_le_log (by norm_num) (by norm_num : (9 : ℝ) ≤ 10)).trans log10bounds.2⟩
  have hlog5 : 0 ≤ log 5 ∧ log 5 ≤ 2 := ⟨log_nonneg (by norm_num), by linarith [log_five_lt_d9]⟩
  fin_cases i
  · change logHeight₁ p ≤ 1.5 ∧ |log (σ p)| ≤ 1.5 ∧ 0.16 ≤ (1.5 : ℝ)
    have hpp : p ^ 2 = p + 1 := by
      apply σ.injective
      simpa only [map_pow, map_add, map_one, hp] using goldenRatio_sq
    have hh := logHeight₁_add_le p 1
    rw [← hpp, logHeight₁_pow, logHeight₁_one, NumberField.totalWeight_eq_finrank] at hh
    have hd' : (Module.finrank ℚ K : ℝ) ≤ 2 := by exact_mod_cast hD
    have hw := mul_le_mul_of_nonneg_right hd' (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    norm_num only [Nat.cast_ofNat] at hh
    rw [hp, abs_of_nonneg (log_nonneg one_lt_goldenRatio.le)]
    refine ⟨by linarith [log_two_lt_d9], ?_, by norm_num⟩
    linarith [log_le_log goldenRatio_pos goldenRatio_lt_two.le, log_two_lt_d9]
  · change logHeight₁ (10 : K) ≤ 5 ∧ |log (σ 10)| ≤ 5 ∧ 0.16 ≤ (5 : ℝ)
    have h10 := nat_height hD (by decide : 0 < 10)
    norm_num only [Nat.cast_ofNat] at h10
    rw [map_ofNat, abs_of_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 10))]
    exact ⟨by linarith [log10bounds.2], by linarith [log10bounds.2], by norm_num⟩
  · change logHeight₁ ((9 : K) / (u * m)) ≤ 12 * (s + 1 : ℝ) ∧
        |log (σ ((9 : K) / (u * m)))| ≤ 12 * (s + 1 : ℝ) ∧ 0.16 ≤ 12 * (s + 1 : ℝ)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hl := log_nat_small hm hs
    have hu2 : u ^ 2 = 5 := by
      apply σ.injective
      rw [map_pow, hu, map_ofNat, sq_sqrt (by norm_num)]
    have huH := nat_height hD (by decide : 0 < 5)
    have h9H := nat_height hD (by decide : 0 < 9)
    norm_num only [Nat.cast_ofNat] at huH h9H
    rw [← hu2, logHeight₁_pow, Nat.cast_ofNat] at huH
    refine ⟨?_, ?_, by linarith⟩
    · rw [div_eq_mul_inv]
      apply (logHeight₁_mul_le _ _).trans
      rw [logHeight₁_inv]
      linarith [logHeight₁_mul_le u (m : K), nat_height hD hm, hl.2, h9.2, hlog5.2]
    · rw [map_div₀, map_ofNat, map_mul, hu, map_natCast,
        log_div (by norm_num) (by positivity), log_mul (by positivity) hm'.ne',
        log_sqrt (by norm_num)]
      exact abs_le.mpr ⟨by linarith [hl.1, hl.2, h9.1, h9.2, hlog5.1, hlog5.2],
        by linarith [hl.1, h9.2, hlog5.1]⟩

end Fib987
