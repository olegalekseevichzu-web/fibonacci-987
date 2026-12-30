import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open Polynomial Real IntermediateField

namespace Fib987

/-- It suffices to work in a real number field of degree at most two containing √5. -/
theorem viaQuadratic {P : Prop}
    (h : ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℝ) (p u : K),
      Module.finrank ℚ K ≤ 2 → σ p = goldenRatio → σ u = √5 → P) : P := by
  let f : ℚ[X] := X ^ 2 - C 5
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval (√5 : ℝ) f = 0 := by
    norm_num [f, sq_sqrt]
  have hi : IsIntegral ℚ (√5 : ℝ) := ⟨f, hf, he⟩
  let K := ℚ⟮(√5 : ℝ)⟯
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let : NumberField K := NumberField.of_module_finite ℚ K
  let σ : K →+* ℝ := K.subtype
  let u : K := ⟨√5, mem_adjoin_simple_self _ _⟩
  have hu : σ u = √5 := rfl
  refine h K σ ((1 + u) / 2) u ?_ ?_ hu
  · change Module.finrank ℚ ℚ⟮(√5 : ℝ)⟯ ≤ 2
    rw [IntermediateField.adjoin.finrank hi]
    have hl : (minpoly ℚ (√5 : ℝ)).natDegree ≤ f.natDegree :=
      natDegree_le_natDegree (minpoly.min ℚ _ hf he)
    simpa [f, natDegree_X_pow_sub_C] using hl
  · rw [map_div₀, map_add, map_one, hu, map_ofNat]

theorem log10bounds : 2 < log 10 ∧ log 10 ≤ 2.5 := by
  rw [log_ten_eq]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

end Fib987
