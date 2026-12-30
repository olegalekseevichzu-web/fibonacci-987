import Fibonacci987.Reduction
import Fibonacci987.Digits
import Fibonacci987.Lower

open Real
namespace Fib987

private lemma enough {s e t : ℕ} (ht : (s+1) * (10^14 * (1+3*e)) ≤ t)
    {x : ℝ} (hx : x ≠ 0) (hu : |x| * 10 ^ t ≤ 100)
    (hl : -(157500000000000 * (s + 1 : ℝ) * (1 + 3 * (e : ℝ))) < log |x|) :
    False := by
  have hh : ((s : ℝ)+1) * (10^14 * (1+3*(e : ℝ))) ≤ t := by exact_mod_cast ht
  have hz : (1 : ℝ) ≤ ((s : ℝ)+1) * (1+3*(e : ℝ)) := by
    exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have he := log_le_log (mul_pos (abs_pos.mpr hx) (by positivity)) hu
  rw [log_mul (abs_pos.mpr hx).ne' (by positivity),
    log_pow, show (100 : ℝ) = 10 ^ 2 by norm_num, log_pow, Nat.cast_ofNat] at he
  have ht2 := mul_le_mul_of_nonneg_left log10bounds.1.le (Nat.cast_nonneg (α := ℝ) t)
  linarith only [hh, hz, he, ht2, hl, log10bounds.2]

/-- The outstanding analytic obligation in reduction A273003.R1.H2.R1. -/
theorem blockGrowth : OMA.R_oeis_a273003_R1_H2_R1.H1 := by
  intro n e d hn he hd hdesc
  let l := Nat.digits 10 (Nat.fib n)
  let t := countGE d l
  let s := countGE (d+1) l
  change t+1 ≤ (s+1) * (10^14 * (1+3*e))
  by_contra! h
  have ht : (s+1) * (10^14 * (1+3*e)) ≤ t := by omega
  have ht3 : 3 ≤ t := by
    have h1 : 1 ≤ s+1 := by omega
    have h2 : 1 ≤ 1+3*e := by omega
    calc
      3 ≤ 1 * (10^14 * 1) := by decide
      _ ≤ (s+1) * (10^14 * (1+3*e)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ ≤ t := ht
  obtain ⟨a,k,m,ha,hk,hm,hu,hv⟩ := decimal hn hd (List.pairwise_reverse.mp hdesc)
  obtain ⟨hm0,hs⟩ := small_gap hn ht3 ha hu hv
  exact enough ht (gap_ne hn hm0) hs (lower hn he hk hm0 hm)

end Fib987
