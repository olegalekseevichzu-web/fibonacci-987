import Fibonacci987.Heights
import Fibonacci987.Binet
import Matveev.Statement

open Real Height

namespace Fib987

-- Adapted from @barislabs, research/oeis-a272615/A272615.lean, commit
-- 3a5d6d4029b9224aa0936db0ecf0697dec0c1ff5, Apache-2.0.
/-- The real Matveev constant for three bases, with the two factors of two included. -/
private theorem matveevConstantBound : Matveev.CReal 3 * 4 ≤ (10 : ℝ)^12 := by
  have hp := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (4.5 : ℝ) ≤ ((5 : ℕ) : ℝ))
  rw [rpow_natCast] at hp
  unfold Matveev.CReal
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reducePow] at *
  nlinarith only [hp]

private lemma cost {D : ℝ} (hd1 : 1 ≤ D) (hd2 : D ≤ 2)
    {n e s : ℕ} (hn : 500 ≤ n) (he : n < 10 ^ e) :
    Matveev.CReal 3 * D ^ 2 * (1 + log D) * (1 + log (n : ℝ)) *
      (1.5 * (5 * (12 * (s + 1 : ℝ)))) ≤
        157500000000000 * (s + 1 : ℝ) * (1 + 3 * (e : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hD : 1 + log D ≤ 1.75 := by
    linarith [log_le_log (by linarith : 0 < D) hd2, log_two_lt_d9]
  have hB : 1 + log (n : ℝ) ≤ 1 + 3 * (e : ℝ) := by
    have hh := log_le_log (by linarith : (0 : ℝ) < n)
      (show (n : ℝ) ≤ 10 ^ e by exact_mod_cast he.le)
    rw [log_pow] at hh
    nlinarith [log10bounds.2, Nat.cast_nonneg (α := ℝ) e]
  have h0 : 0 ≤ Matveev.CReal 3 := by unfold Matveev.CReal; positivity
  have hC : Matveev.CReal 3 * D ^ 2 ≤ 10 ^ 12 :=
    (mul_le_mul_of_nonneg_left (show D ^ 2 ≤ 4 by nlinarith) h0).trans matveevConstantBound
  have hfac := mul_le_mul hC hD
    (show 0 ≤ 1 + log D by linarith [log_nonneg hd1]) (by norm_num)
  have hfac' := mul_le_mul hfac hB
    (show 0 ≤ 1 + log (n : ℝ) by linarith [log_nonneg hn1]) (by norm_num)
  apply (mul_le_mul_of_nonneg_right hfac' (by positivity :
    (0 : ℝ) ≤ 1.5 * (5 * (12 * (s + 1 : ℝ))))).trans
  exact le_of_eq (by ring)

/-- Real Matveev with bases φ, 10 and 9/(√5 m), and exponents n, -k, 1. -/
theorem lower {n e s k m : ℕ} (hn : 500 ≤ n) (he : n < 10 ^ e)
    (hk : k ≤ n) (hm : 0 < m) (hs : m ≤ 9 * 10 ^ s) :
    -(157500000000000 * (s + 1 : ℝ) * (1 + 3 * (e : ℝ))) < log |gap n k m| := by
  apply viaQuadratic
  intro K inst nf σ p u hD hp hu
  let α : Fin 3 → K := ![p, 10, 9 / (u * m)]
  let b : Fin 3 → ℤ := ![(n : ℤ), -(k : ℤ), 1]
  let A : Fin 3 → ℝ := ![1.5, 5, 12 * (s + 1 : ℝ)]
  have hpos : ∀ i, 0 < σ (α i) := by
    intro i
    fin_cases i <;> simp [α, map_div₀, map_ofNat, hp, hu] <;> positivity
  have hb : ∀ i, (|b i| : ℝ) ≤ n := by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    intro i
    fin_cases i <;> simp [b] <;> linarith
  have hprod : σ (∏ i, α i ^ b i) - 1 = gap n k m := by
    simp [Fin.prod_univ_three, α, b, map_ofNat, hp, hu, gap, zpow_neg, div_eq_mul_inv]
  have hnz : (∏ i, α i ^ b i) ≠ 1 := by
    intro h
    apply gap_ne (k := k) hn hm
    rw [← hprod, h, map_one, sub_self]
  have hl := Matveev.matveev_real σ (by decide : 0 < 3) α hpos b A
    (parameters σ p u hD hp hu hm hs) _ hb hnz
  have hprodA : (∏ i, A i) = 1.5 * (5 * (12 * (s + 1 : ℝ))) := by
    simp [Fin.prod_univ_three, A, mul_assoc]
  dsimp only at hl
  rw [hprod, hprodA] at hl
  have h1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  exact lt_of_le_of_lt (neg_le_neg (cost (s := s) h1 (by exact_mod_cast hD) hn he)) hl

end Fib987
