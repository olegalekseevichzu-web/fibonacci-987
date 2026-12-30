import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Decimal approximation used in the proof of A273003.
The digits are written units first.  We retain the digits strictly above d
and replace the d-block and everything to its right by a geometric series.
-/
namespace Fib987

def countGE (d : ℕ) (l : List ℕ) := l.countP (fun x => d ≤ x)

private lemma all_count {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, d ≤ x) :
    countGE d l = l.length := by
  apply List.countP_eq_length.mpr
  simpa using h

private lemma count_cons (x d : ℕ) (l : List ℕ) :
    countGE d (x :: l) = countGE d l + if d ≤ x then 1 else 0 := by
  simp [countGE, List.countP_cons]

private theorem decimal_aux (d : ℕ) (hd : d < 10) (l : List ℕ)
    (hl : l.Pairwise (· ≤ ·)) (hbase : ∀ x ∈ l, x < 10) :
    ∃ a k m : ℕ, a + countGE d l = l.length ∧ k ≤ l.length ∧
      m ≤ 9 * 10 ^ countGE (d+1) l ∧
      m * 10 ^ k ≤ 9 * Nat.ofDigits 10 l + d * 10 ^ a ∧
      9 * Nat.ofDigits 10 l + 9 + d * 10 ^ a ≤ m * 10 ^ k + 9 * 10 ^ a := by
  induction l with
  | nil =>
    refine ⟨0, 0, d, ?_⟩
    simp [countGE, Nat.ofDigits] <;> omega
  | cons x l ih =>
    obtain ⟨hxl, hpair⟩ := List.pairwise_cons.mp hl
    have hx := hbase x List.mem_cons_self
    rcases lt_trichotomy x d with h | h | h
    · obtain ⟨a,k,m,ha,hk,hm,hu,hv⟩ :=
        ih hpair (fun y hy => hbase y (List.mem_cons_of_mem _ hy))
      refine ⟨a+1, k+1, m, ?_⟩
      rw [count_cons, count_cons, ite_eq_right (by omega : ¬d ≤ x),
        ite_eq_right (by omega : ¬d+1 ≤ x), Nat.add_zero, Nat.add_zero, List.length_cons,
        Nat.ofDigits_cons, pow_succ, pow_succ]
      exact ⟨by omega, by omega, hm, by linarith only [hu, Nat.zero_le x],
        by linarith only [hv, hx]⟩
    · subst x
      obtain ⟨a,k,m,ha,hk,hm,hu,hv⟩ :=
        ih hpair (fun y hy => hbase y (List.mem_cons_of_mem _ hy))
      rw [all_count hxl] at ha
      have ha0 : a = 0 := by omega
      subst a
      simp only [pow_zero, mul_one] at hu hv
      refine ⟨0, k+1, m, ?_⟩
      rw [count_cons, count_cons, ite_eq_left (le_refl d),
        ite_eq_right (by omega : ¬d+1 ≤ d), Nat.add_zero, all_count hxl, List.length_cons,
        Nat.ofDigits_cons, pow_succ, pow_zero, mul_one, mul_one]
      exact ⟨by omega, by omega, hm, by linarith only [hu], by linarith only [hv]⟩
    · have hhi : ∀ y ∈ x :: l, d + 1 ≤ y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact le_trans h (hxl y hy)
      have hlo : ∀ y ∈ x :: l, d ≤ y := fun y hy => le_trans (by omega) (hhi y hy)
      have hb := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hbase
      refine ⟨0, 0, 9 * Nat.ofDigits 10 (x :: l) + d, ?_⟩
      rw [all_count hlo, all_count hhi]
      simp only [pow_zero, mul_one, zero_add]
      exact ⟨trivial, Nat.zero_le _, by omega, le_rfl, by omega⟩

private lemma fib_lt_ten (n : ℕ) : Nat.fib n < 10 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [pow_succ, Nat.fib_add_two]
      have h := Nat.fib_le_fib_succ (n := n)
      omega

theorem decimal {n d : ℕ} (hn : 500 ≤ n) (hd : d < 10)
    (hl : (Nat.digits 10 (Nat.fib n)).Pairwise (· ≤ ·)) :
    let l := Nat.digits 10 (Nat.fib n)
    ∃ a k m : ℕ, 10 ^ (a + countGE d l) ≤ 10 * Nat.fib n ∧ k ≤ n ∧
      m ≤ 9 * 10 ^ countGE (d+1) l ∧
      m * 10 ^ k ≤ 9 * Nat.fib n + 9 * 10 ^ a ∧
      9 * Nat.fib n ≤ m * 10 ^ k + 9 * 10 ^ a := by
  dsimp only
  have hf : Nat.fib n ≠ 0 := (Nat.fib_pos.mpr (by omega : 0 < n)).ne'
  obtain ⟨a,k,m,ha,hk,hm,hu,hv⟩ :=
    decimal_aux d hd _ hl (fun _ hx => Nat.digits_lt_base (by decide) hx)
  rw [Nat.ofDigits_digits] at hu hv
  have hh := Nat.base_pow_length_digits_le 10 (Nat.fib n) (by decide) hf
  have hb : (Nat.digits 10 (Nat.fib n)).length ≤ n := by
    by_contra! h
    have hi := Nat.pow_le_pow_right (by decide : 0 < 10) h
    rw [pow_succ] at hi
    have hlt := fib_lt_ten n
    omega
  refine ⟨a, k, m, by rwa [ha], hk.trans hb, hm, ?_, by omega⟩
  exact hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show d ≤ 9 by omega)) _)

end Fib987
