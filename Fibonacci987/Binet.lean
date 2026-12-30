import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real
namespace Fib987

noncomputable def gap (n k m : ℕ) : ℝ :=
  goldenRatio ^ n / 10 ^ k * (9 / (√5 * m)) - 1

private lemma conjugate_small (n : ℕ) (hn : 500 ≤ n) :
    0 < |9 * goldenConj ^ n / √5| ∧ |9 * goldenConj ^ n / √5| < 1 := by
  have hs : (0 : ℝ) < √5 := by positivity
  have hs2 : (√5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
  have hlo : (2 : ℝ) < √5 := by nlinarith
  have hhi : (√5 : ℝ) < 7/3 := by nlinarith
  have hu : |goldenConj| ≤ 2/3 := by
    rw [abs_of_neg goldenConj_neg]
    unfold goldenConj
    linarith
  constructor
  · exact abs_pos.mpr (div_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ goldenConj_ne_zero)) hs.ne')
  · rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, one_mul, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    have hi : |goldenConj| ^ n ≤ ((2 : ℝ) / 3) ^ 4 :=
      (pow_le_pow_left₀ (abs_nonneg _) hu n).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    linarith

private lemma gap_identity {n k m : ℕ} (hm : 0 < m) :
    gap n k m * ((m * 10 ^ k : ℕ) : ℝ) =
      ((9 * Nat.fib n : ℕ) : ℝ) - ((m * 10 ^ k : ℕ) : ℝ) +
        9 * goldenConj ^ n / √5 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h5 : (0 : ℝ) < √5 := by positivity
  unfold gap
  push_cast
  rw [coe_fib_eq]
  field_simp
  <;> ring

/-- Binet's second term, multiplied by 9, is nonzero and strictly smaller
than the distance between two different integers. -/
theorem gap_ne {n k m : ℕ} (hn : 500 ≤ n) (hm : 0 < m) : gap n k m ≠ 0 := by
  intro h
  have he := gap_identity (k := k) (n := n) hm
  rw [h, zero_mul] at he
  obtain ⟨hl,hu⟩ := conjugate_small n hn
  obtain ⟨ha,hb⟩ := abs_lt.mp hu
  rcases lt_trichotomy (9 * Nat.fib n) (m * 10 ^ k) with hlt | heq | hgt
  · have hi : ((9 * Nat.fib n : ℕ) : ℝ) + 1 ≤ ((m * 10 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · rw [heq, sub_self, zero_add] at he
    exact (abs_pos.mp hl) he.symm
  · have hi : ((m * 10 ^ k : ℕ) : ℝ) + 1 ≤ ((9 * Nat.fib n : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-- A prefix of t digits forces an error at most 100 / 10^t. -/
theorem small_gap {n k m a t : ℕ} (hn : 500 ≤ n) (ht : 3 ≤ t)
    (hsize : 10 ^ (a + t) ≤ 10 * Nat.fib n)
    (hu : m * 10 ^ k ≤ 9 * Nat.fib n + 9 * 10 ^ a)
    (hv : 9 * Nat.fib n ≤ m * 10 ^ k + 9 * 10 ^ a) :
    0 < m ∧ |gap n k m| * 10 ^ t ≤ 100 := by
  rw [pow_add] at hsize
  have hlarge : 1000 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide : 0 < 10) ht
  have hscale := Nat.mul_le_mul_left (10 ^ a) hlarge
  have hp : 0 < 10 ^ a := Nat.pow_pos (by decide)
  have hW : Nat.fib n ≤ m * 10 ^ k := by omega
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz, zero_mul] at hW
    omega
  refine ⟨hm, ?_⟩
  have hW' : (0 : ℝ) < ((m * 10 ^ k : ℕ) : ℝ) := by positivity
  have hsize' : (10 : ℝ) ^ a * 10 ^ t ≤ 10 * ((m * 10 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hsize.trans (Nat.mul_le_mul_left 10 hW)
  have hu' : ((m * 10 ^ k : ℕ) : ℝ) ≤ ((9 * Nat.fib n : ℕ) : ℝ) + 9 * 10 ^ a := by
    exact_mod_cast hu
  have hv' : ((9 * Nat.fib n : ℕ) : ℝ) ≤ ((m * 10 ^ k : ℕ) : ℝ) + 9 * 10 ^ a := by
    exact_mod_cast hv
  have hi : 1 ≤ (10 : ℝ) ^ a := one_le_pow₀ (by norm_num)
  have hsmall : |gap n k m| * ((m * 10 ^ k : ℕ) : ℝ) ≤ 10 * 10 ^ a := by
    rw [← abs_of_pos hW', ← abs_mul, gap_identity hm]
    obtain ⟨hc,hd⟩ := abs_lt.mp (conjugate_small n hn).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_of_mul_le_mul_right _ hW'
  have hh := mul_le_mul_of_nonneg_right hsmall (show (0 : ℝ) ≤ 10 ^ t by positivity)
  linarith only [hh, hsize']

end Fib987
