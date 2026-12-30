import Fibonacci987.Reduction

/-!
# OEIS A273003 — finite sieve for the low digits of descending Fibonacci numbers

Credit: @vincentkoc

This Lean proof formalizes the suffix sieve proposed by @olegalekseevichzu-web
in OMA reduction #113857 for the statement contributed by @eltociear.
The OEIS sequence is due to Alonso del Arte. The four parameter triples
and cutoffs are those of the reduction.

We enumerate admissible low decimal digits by lifting the index modulo
15 · 10^j. At the midpoint the square of the current decimal modulus
is divisible by the final modulus. The remaining jumps therefore act
linearly, and a checked modular inverse tests each possible upper suffix.
Each root's finite search is partitioned into consecutive address intervals, so
individual kernel checks can release their working memory.

AI assistance: OpenAI Codex.
-/
namespace FibSuffix
open OMA.S_oeis_a273003

abbrev Pair := ℕ × ℕ

/-- Coordinates of a power of X modulo X²-X-1, in the basis X,1. -/
def value : ℕ → Pair
  | 0 => (0,1)
  | n+1 => let (a,b) := value n; (a+b,a)

def prod (x y : Pair) : Pair :=
  (x.1*y.1+x.1*y.2+x.2*y.1, x.1*y.1+x.2*y.2)

def cut (m : ℕ) (x : Pair) : Pair := (x.1%m,x.2%m)
def mul (m : ℕ) (x y : Pair) : Pair := cut m (prod x y)

theorem first (n : ℕ) : (value n).1 = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 =>
    change (value (n+1)).1 + (value n).1 = _
    rw [h0,h1,Nat.fib_add_two,Nat.add_comm]

theorem value_add (n t : ℕ) : value (n+t) = prod (value n) (value t) := by
  induction t with
  | zero => simp [value, prod]
  | succ t ih =>
    rw [Nat.add_succ]
    change ((value (n+t)).1 + (value (n+t)).2, (value (n+t)).1) = _
    rw [ih]
    ext <;> simp [prod,value] <;> ring

theorem mul_cut (m : ℕ) (x y : Pair) : mul m (cut m x) (cut m y) = cut m (prod x y) := by
  ext <;> simp only [mul, cut, prod] <;> simp [Nat.add_mod, Nat.mul_mod]

def atIndex (m n : ℕ) := cut m (value n)

theorem shift (m n t : ℕ) :
    mul m (atIndex m n) (atIndex m t) = atIndex m (n+t) := by
  rw [atIndex,atIndex,mul_cut,atIndex,value_add]

/-- Least-significant-first decimal prefixes, retaining zeros within the specified width. -/
def low (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | w+1, lo, x =>
    decide (lo ≤ x%10 ∧ x%10 < k) && low k w (x%10) (x/10)

theorem low_of_count (k w lo x : ℕ) (hs : (Nat.digits 10 x).Pairwise (· ≤ ·))
    (hl : ∀ d ∈ Nat.digits 10 x, lo ≤ d)
    (hc : w ≤ (Nat.digits 10 x).countP (fun d => d < k)) : low k w lo x = true := by
  induction w generalizing x lo with
  | zero => rfl
  | succ w ih =>
    have hx : x ≠ 0 := by rintro rfl; simp at hc
    rw [Nat.digits_eq_cons_digits_div (by decide) hx] at hs hl hc
    obtain ⟨tail,order⟩ := List.pairwise_cons.mp hs
    have hd : x%10 < k := by
      by_contra! high
      have z : (Nat.digits 10 (x / 10)).countP (fun d => decide (d < k)) = 0 := by
        rw [List.countP_eq_zero]
        intro d hd
        simp only [decide_eq_true_eq, not_lt]
        exact high.trans (tail d hd)
      simp [Nat.not_lt.mpr high, z] at hc
    simp only [List.countP_cons, decide_eq_true hd, ↓reduceIte] at hc
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hl _ (.head _),hd⟩,
      ih _ _ order tail (by omega)⟩

theorem prefix_of_counterexample {n k w : ℕ} (hd : IsDescendingDigits (Nat.fib n))
    (hc : w ≤ (Nat.digits 10 (Nat.fib n)).countP (fun d => d < k)) :
    low k w 0 (Nat.fib n) = true :=
  low_of_count _ _ _ _ (List.pairwise_reverse.mp hd) (fun _ _ => Nat.zero_le _) hc

def fast (m : ℕ) : ℕ → Pair :=
  Nat.binaryRec (cut m (0,1)) fun b _ v =>
    let s := mul m v v
    if b then mul m s (cut m (1,0)) else s

theorem fast_eq (m n : ℕ) : fast m n = atIndex m n := by
  refine Nat.binaryRec' ?_ ?_ n
  · rfl
  · intro b i h ih
    unfold fast
    rw [Nat.binaryRec_eq b i (Or.inr h)]
    change (if b then mul m (mul m (fast m i) (fast m i)) (atIndex m 1)
      else mul m (fast m i) (fast m i)) = _
    rw [ih,shift]
    cases b <;> simp [Nat.bit, two_mul, shift]

theorem period {s m : ℕ} (h : atIndex m s = atIndex m 0) (r t : ℕ) :
    atIndex m (r+s*t) = atIndex m r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← shift, h, shift, Nat.add_zero, ih]

def digit (x j : ℕ) := x / 10^j % 10

theorem digit_succ (x j : ℕ) : digit x (j+1) = digit (x/10) j := by
  simp only [digit, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem low_at {k w x lo : ℕ} (h : low k w lo x = true) (i : ℕ) (hi : i < w) :
    digit x i < k ∧ (if i=0 then lo else digit x (i-1)) ≤ digit x i := by
  induction w generalizing x lo i with
  | zero => omega
  | succ w ih =>
    change (decide (lo ≤ x%10 ∧ x%10 < k) && _) = true at h
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨left,right⟩ := of_decide_eq_true head
    cases i with
    | zero => simpa [digit] using And.intro right left
    | succ i =>
      have ht := ih tail i (by omega)
      cases i with
      | zero => simpa [digit_succ,digit] using ht
      | succ i =>
        simpa only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one,
          digit_succ] using ht

theorem digit_congr {x y j : ℕ} (h : x ≡ y [MOD 10^(j+1)]) :
    digit x j = digit y j := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self x, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^j) (by simpa [Nat.ModEq,pow_succ] using h : x % (10^j*10) = y % (10^j*10))

theorem low_congr {k w x y lo : ℕ} (h : x ≡ y [MOD 10^w]) :
    low k w lo x = low k w lo y := by
  induction w generalizing lo x y with
  | zero => rfl
  | succ w ih =>
    have h0 : x%10 = y%10 := h.of_dvd (by simp [pow_succ])
    have hq : x/10 ≡ y/10 [MOD 10^w] := by
      rw [Nat.ModEq, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
      exact congrArg (· / 10) (by simpa [Nat.ModEq,Nat.pow_succ'] using h : x % (10*10^w) = y % (10*10^w))
    simp only [low, h0, ih hq]

end FibSuffix

open FibSuffix OMA.S_oeis_a273003

namespace FibRunner

/-- A stride from three decimal places onward. -/
def periodStep (j : ℕ) := 15*10^j

def advanceDigit (Q a b t : ℕ) := (a/Q + ((9*a+8*b)%10)*t)%10

theorem lifted {Q a b c d t : ℕ} (hQ : 0 < Q)
    (hc : c ≡ Q*(8*t) [MOD Q*10]) (hd : d ≡ 1+Q*t [MOD Q*10]) :
    (a*c+a*d+b*c)/Q%10 = advanceDigit Q a b t := by
  have h := ((hc.mul_left a).add (hd.mul_left a)).add (hc.mul_left b)
  have e : a*(Q*(8*t))+a*(1+Q*t)+b*(Q*(8*t))=a+Q*((9*a+8*b)*t) := by ring
  rw [e] at h
  calc
    _ = (a+Q*((9*a+8*b)*t))/Q%10 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (a+_)]
      exact congrArg (· / Q) h
    _ = _ := by
      rw [Nat.add_mul_div_left _ _ hQ]
      simp [advanceDigit, Nat.add_mod, Nat.mul_mod]

def key (tab base : ℕ) : ℕ := (tab >>> (40*base))%1099511627776

/-- Iterate the packed list of eligible multipliers. The zero nibble ends the list. -/
def visit (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ rest code =>
    if code=0 then true else f ((code%16)-1) && rest (code/16)) fuel

def decoded : ℕ → ℕ → List ℕ
  | 0,_ => []
  | f+1,c => if c=0 then [] else ((c%16)-1)::decoded f (c/16)

theorem visit_congr {f : ℕ → Bool} {l code : ℕ} (h : visit f l code = true) :
    ∀ t ∈ decoded l code, f t = true := by
  induction l generalizing code with
  | zero => simp [decoded]
  | succ l ih =>
    by_cases hc : code=0
    · simp [hc,decoded]
    · simp only [visit,hc,if_false,Bool.and_eq_true_iff] at h
      simpa [decoded,hc] using And.intro h.1 (ih h.2)

-- Each level gets the ten precomputed modular Fibonacci jumps. Fetch a jump by lookup.
structure Stage where
  power : ℕ
  stride : ℕ
  jumps : List Pair
  deriving DecidableEq

def stage (M j : ℕ) : Stage := ⟨10^(j+1),periodStep j,
  (List.range 10).map fun t => fast M (periodStep j*t)⟩

def levels (M : ℕ) : ℕ → ℕ → List Stage
  | _,0 => []
  | j,n+1 => stage M j :: levels M (j+1) n

def validAt (j : ℕ) : Bool :=
  let Q := 10^(j+1)
  (List.range 10).all fun t =>
    fast (Q*10) (periodStep j*t) == cut (Q*10) (Q*(8*t),1+Q*t)

theorem jump_residue {j t : ℕ} (v : validAt j = true) (ht : t < 10) :
    atIndex (10^(j+1)*10) (periodStep j*t) =
      cut (10^(j+1)*10) (10^(j+1)*(8*t),1+10^(j+1)*t) := by
  have h := List.all_eq_true.mp v t (List.mem_range.mpr ht)
  simpa only [beq_iff_eq,fast_eq] using h

theorem cut_cut {m M : ℕ} (dvd : m ∣ M) (p : Pair) :
    cut m (cut M p) = cut m p := by
  ext <;> simp [cut,Nat.mod_mod_of_dvd _ dvd]

theorem smaller {m M n : ℕ} (dvd : m ∣ M) :
    cut m (atIndex M n) = atIndex m n := cut_cut dvd _

theorem goodPeriod {j : ℕ} (v : validAt j = true) :
    atIndex (10^(j+1)) (periodStep j) = atIndex (10^(j+1)) 0 := by
  let Q := 10^(j+1)
  have h := congrArg (cut Q) (jump_residue v (by decide : 1<10))
  change cut Q (atIndex (Q*10) (periodStep j*1)) = cut Q (cut (Q*10) (Q*(8*1),1+Q*1)) at h
  rw [smaller (dvd_mul_right Q 10),cut_cut (dvd_mul_right Q 10)] at h
  simpa [Q,cut,atIndex,value,Nat.mul_mod_right] using h

theorem same {m M r n j t : ℕ} (hm : m ∣ M) (hp : m ∣ 10^(j+1))
    (ok : validAt j = true) (hn : n = r+periodStep j*t) :
    cut m (atIndex M r) = atIndex m n := by
  rw [smaller hm]
  have h := congrArg (cut m) (period (goodPeriod ok) r t)
  simpa only [smaller hp,← hn] using h.symm

theorem nextDigit {j t r : ℕ} (ok : validAt j = true) (ht : t<10) :
    digit (Nat.fib (r+periodStep j*t)) (j+1) =
    advanceDigit (10^(j+1)) (value r).1 (value r).2 t := by
  let N := periodStep j*t
  have h := jump_residue ok ht
  obtain ⟨hc,hd⟩ := Prod.mk.inj (show (((value N).1%_,(value N).2%_) : Pair) = _ from h)
  rw [← first,value_add]
  change ((value r).1*(value N).1 + (value r).1*(value N).2 + (value r).2*(value N).1) /
    10^(j+1)%10 = _
  exact lifted (by positivity) hc hd

def covered (k c : ℕ) (book : List ℕ) : Bool :=
  (List.range k).all fun lo => (List.range 10).all fun base => (List.range 10).all fun t =>
    let d := (base+c*t)%10
    decide (lo ≤ d ∧ d < k → t ∈ decoded 10 (key (book[lo]?.getD 0) base))

theorem covered_mem {k c lo base t : ℕ} {book : List ℕ} (ok : covered k c book = true)
    (hl : lo < k) (hb : base<10) (ht : t<10) (h : lo ≤ (base+c*t)%10 ∧ (base+c*t)%10<k) :
    t ∈ decoded 10 (key (book[lo]?.getD 0) base) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok lo (List.mem_range.mpr hl)) base (List.mem_range.mpr hb))
      t (List.mem_range.mpr ht)) h


/-- The slope only uses the Fibonacci pair modulo ten. -/
def slope (x : Pair) := (9*x.1+8*x.2)%10

theorem slope_congr {x y : Pair} (h : cut 10 x = cut 10 y) : slope x = slope y := by
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  change x.1 ≡ y.1 [MOD 10] at hp
  change x.2 ≡ y.2 [MOD 10] at hq
  exact (hp.mul_left 9).add (hq.mul_left 8)

theorem jump_lookup {M j t : ℕ} (ht : t < 10) :
    (((stage M j).jumps[t]?).getD (0,0)) = atIndex M (periodStep j*t) := by
  simp [stage, ht, fast_eq]

theorem low_take {k w l x lo : ℕ} (h : low k w lo x=true) (hle : l ≤ w) :
    low k l lo x=true := by
  induction l generalizing w x lo with
  | zero => rfl
  | succ l ih =>
    cases w with
    | zero => omega
    | succ w =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨hl, ih hr (by omega)⟩

def candidates (k w : ℕ) : List (ℕ × Pair) :=
  ((List.range 1500).map fun r => (r,fast (10^w) r)).filter fun z => low k 3 0 z.2.1

def booksOk (k : ℕ) (books : List (List ℕ)) : Bool :=
  (List.range 10).all fun c => covered k c (books[c]?.getD [])

end FibRunner

open FibSuffix FibRunner
namespace FibAffine

theorem drop_square {M Q u v : ℕ} (h : M ∣ Q^2) (c : ℕ) (e : u=v+Q^2*c) :
    u%M=v%M := by
  rw [e, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h c)]
  simp

/-- Once Q² contains the working modulus, all powers of a Fibonacci jump
are linear in the number of jumps. -/
theorem linear_jump {M Q p A V : ℕ} (hq : M ∣ Q^2)
    (seed : atIndex M p = cut M (Q*A,1+Q*V)) (t : ℕ) :
    atIndex M (p*t)=cut M (Q*(t*A),1+Q*(t*V)) := by
  induction t with
  | zero => simp [atIndex,value,cut]
  | succ t ih =>
    rw [Nat.mul_succ,← shift,ih,seed,mul_cut]
    apply Prod.ext
    · apply drop_square hq (t*A*A+2*t*A*V)
      simp only [prod]
      ring
    · apply drop_square hq (t*A*A+t*V*V)
      simp only [prod]
      ring

theorem high_value {M Q H p r z A V : ℕ} (hm : M = Q*H) (pos : 0<Q)
    (hq : M ∣ Q^2) (seed : atIndex M p = cut M (Q*A,1+Q*V)) :
    let x := atIndex M r
    Nat.fib (r+p*z)/Q%H=(x.1/Q+((x.1+x.2)*A+x.1*V)*z)%H := by
  intro x
  have he := congrArg Prod.fst (shift M r (p*z)).symm
  rw [linear_jump hq seed] at he
  change Nat.fib (r+p*z)/Q%H=_
  have hp : Nat.fib (r+p*z)%M=(x.1+Q*(((x.1+x.2)*A+x.1*V)*z))%M := by
    change (value (r+p*z)).1 % M = _ at he
    rw [first] at he
    rw [he]
    change (x.1*((Q*(z*A))%M)+x.1*((1+Q*(z*V))%M)+x.2*((Q*(z*A))%M))%M=_
    calc
      _ = (x.1*(Q*(z*A))+x.1*(1+Q*(z*V))+x.2*(Q*(z*A)))%M := by
        simp [Nat.add_mod,Nat.mul_mod]
      _ = _ := by congr 1; ring
  rw [← Nat.mod_mul_right_div_self,← hm,hp,hm,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ pos]

def ones (l : ℕ) := (10^l-1)/9

theorem ones_succ (l : ℕ) : ones (l+1)=1+10*ones l := by
  have h : ∀ i : ℕ, 10^i = 1+9*ones i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      unfold ones
      rw [pow_succ]
      have pos := pow_pos (by decide : 0<10) i
      have eqv : 10^i*10=10+90*ones i := by omega
      rw [eqv];omega
  have h0 := h l
  have h1 := h (l+1)
  rw [pow_succ] at h1
  omega

theorem uniform {k lo : ℕ} (hk : k=lo+1) (l x : ℕ) (h : low k l lo x=true) :
    x%10^l=lo*ones l := by
  induction l generalizing x with
  | zero => simp [ones,Nat.mod_one]
  | succ l ih =>
    obtain ⟨hc,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨lb,ub⟩ := of_decide_eq_true hc
    have eq : x%10=lo := by omega
    change low k l (x%10) (x/10)=true at tail
    rw [eq] at tail
    have hi := ih _ tail
    have eq2 : x%10^(l+1)/10=x/10%10^l := by
      rw [Nat.pow_succ',Nat.mod_mul_right_div_self]
    have eq3 : x%10^(l+1)%10=lo := by rw [Nat.pow_succ',Nat.mod_mul_right_mod,eq]
    have joinDigits := Nat.mod_add_div (x%10^(l+1)) 10
    rw [eq2,eq3,hi] at joinDigits
    rw [← joinDigits,ones_succ]; ring

/-- Visit the weakly increasing digit strings, closing constant suffixes in one step. -/
def words (k : ℕ) (test : ℕ → Bool) (len : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ v => test v) (fun l rest lo power v =>
    if k=lo+1 then test (v+power*(lo*ones (l+1))) else
      (List.range (k-lo)).all fun t =>
        rest (lo+t) (power*10) (v+power*(lo+t))) len

theorem words_complete {k val x lo len power : ℕ} {test : ℕ → Bool}
    (h : low k len lo x=true) (hw : words k test len lo power val=true) :
    test (val+power*(x%10^len)) = true := by
  induction len generalizing lo x power val with
  | zero =>
    simp only [pow_zero,Nat.mod_one,Nat.mul_zero,Nat.add_zero]
    exact hw
  | succ l ih =>
    by_cases hk : k=lo+1
    · rw [uniform hk _ _ h]
      simpa [words,hk] using hw
    · obtain ⟨hc,tail⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨lb,ub⟩ := of_decide_eq_true hc
      let d := x%10
      have eq : lo+(d-lo)=d := by omega
      change (if k=lo+1 then _ else _) = true at hw
      rw [if_neg hk] at hw
      have child := List.all_eq_true.mp hw (d-lo) (List.mem_range.mpr (by omega))
      change words k test l (lo+(d-lo)) (power*10) (val+power*(lo+(d-lo)))=true at child
      rw [eq] at child
      have done := ih tail child
      have ev : x%10^(l+1) = d+10*((x/10)%10^l) := by
        have e := Nat.mod_add_div (x%10^(l+1)) 10
        rw [Nat.pow_succ',Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
        simpa [d,Nat.pow_succ'] using e.symm
      rw [ev,show val+power*(d+10*(x/10%10^l))=val+power*d+power*10*(x/10%10^l) by ring]
      exact done

theorem low_tail (k j l lo x : ℕ) (h : low k (j+1+l) lo x=true) :
    low k l (digit x j) (x/10^(j+1))=true := by
  induction j generalizing lo x with
  | zero =>
    rw [show 0+1+l=l+1 by omega] at h
    simpa [digit] using (Bool.and_eq_true_iff.mp h).2
  | succ j ih =>
    have e : j+1+1+l=(j+1+l)+1 := by omega
    rw [e] at h
    have ht := ih _ _ (Bool.and_eq_true_iff.mp h).2
    simpa only [digit_succ,Nat.pow_succ',Nat.div_div_eq_div_mul] using ht


def inverseGuess (m d : ℕ) : ℕ :=
  Nat.rec ((d%10)^3%10) (fun _ e => e*(m+2 - ((d*e)%m))%m) 8

def factorGuess (d : ℕ) :=
  if d%2=1 then 1 else if d%4=2 then 2 else if d%8=4 then 4 else 8

def rejects (B r p H base D g E W : ℕ) : Bool :=
  let y := (E*(W+H-base))%H
  let t := y/g
  decide (y%g≠0 ∨ B ≤ r+p*t ∨ r+p*t<500 ∨ (base+D*t)%H≠W)

theorem rejects_false {B r p H base D g E W z : ℕ}
    (gpos : 0<g) (hbase : base<H) (bounded : g*B ≤ H*p)
    (unit : D*E ≡ g [MOD H]) (small : r+p*z<B) (large : 500≤r+p*z)
    (target : (base+D*z)%H=W) : rejects B r p H base D g E W=false := by
  have gz : g*z<H := by
    have h₁ : p*z<B := by omega
    have h₂ := (Nat.mul_lt_mul_of_pos_left h₁ gpos).trans_le bounded
    by_contra! bad
    have h₃ := Nat.mul_le_mul_right p bad
    rw [show g*(p*z)=g*z*p by ring] at h₂
    omega
  have hh : W ≡ base+D*z [MOD H] := by
    rw [← target]; exact Nat.mod_modEq _ _
  have delta : W+H-base ≡ D*z [MOD H] := by
    apply Nat.ModEq.add_left_cancel' base
    rw [Nat.add_sub_of_le (by omega : base ≤ W+H)]
    exact (show W+H ≡ W [MOD H] by simp [Nat.ModEq]).trans hh
  have eq : (E*(W+H-base))%H=g*z := by
    calc
      _ = (E*(D*z))%H := delta.mul_left E
      _ = ((D*E)*z)%H := by congr 1; ring
      _ = (g*z)%H := unit.mul_right z
      _ = g*z := Nat.mod_eq_of_lt gz
  simp [rejects,eq,Nat.mul_div_cancel_left _ gpos,target,small,Nat.not_lt.mpr large]

def terminal (k l B p Q H A V r a b lo : ℕ) : Bool :=
  let D := ((a+b)*A+a*V)%H
  let g := factorGuess D
  let E := inverseGuess H (D/g)
  if g=0 ∨ H*p<g*B ∨ (D*E)%H ≠ g%H then false else
    words k (rejects B r p H (a/Q) D g E) l lo 1 0

theorem terminal_sound {k l j w r z p B A V n : ℕ}
    (width : w=j+1+l) (enough : l≤j+1) (hn : 500≤n) (hb : n<B)
    (eq : n=r+p*z) (lowN : low k w 0 (Nat.fib n)=true)
    (jump : atIndex (10^w) p=cut (10^w) (10^(j+1)*A,1+10^(j+1)*V)) :
    let x := atIndex (10^w) r
    terminal k l B p (10^(j+1)) (10^l) A V r x.1 x.2 (digit (Nat.fib n) j) = false := by
  intro x
  let M:=10^w
  let Q:=10^(j+1)
  let H:=10^l
  let D:=((x.1+x.2)*A+x.1*V)%H
  let g:=factorGuess D
  let E:=inverseGuess H (D/g)
  have hm : M=Q*H := by simp [M,Q,H,width,pow_add]
  have pos : 0<Q := by dsimp [Q];positivity
  have posM : 0<M := by dsimp [M];positivity
  have sq : M∣Q^2 := by
    rw [hm,pow_two]
    exact Nat.mul_dvd_mul_left Q (Nat.pow_dvd_pow 10 enough)
  have base : x.1/Q<H := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    change (value r).1 % M < H*Q
    rw [Nat.mul_comm,← hm]
    exact Nat.mod_lt _ posM
  let W := Nat.fib n/Q%H
  have hW : (x.1/Q+D*z)%H=W := by
    have actual := high_value (r := r) (z := z) hm pos sq jump
    change Nat.fib (r+p*z)/Q%H= (x.1/Q+((x.1+x.2)*A+x.1*V)*z)%H at actual
    change (x.1/Q+(((x.1+x.2)*A+x.1*V)%H)*z)%H=Nat.fib n/Q%H
    rw [eq,actual]
    simp [Nat.add_mod,Nat.mul_mod]
  change (if g=0 ∨ H*p<g*B ∨ (D*E)%H ≠ g%H then false else _) = false
  split
  · rfl
  · rename_i ok
    push Not at ok
    apply Bool.eq_false_iff.mpr
    intro pass
    have tail := low_tail k j l 0 (Nat.fib n) (width ▸ lowN)
    have legal := words_complete tail pass
    change rejects B r p H (x.1/Q) D g E (0+1*((Nat.fib n/Q)%H))=true at legal
    simp only [Nat.one_mul,Nat.zero_add] at legal
    have bad := rejects_false (Nat.pos_of_ne_zero ok.1) base ok.2.1 ok.2.2
      (eq ▸ hb) (eq ▸ hn) hW
    exact Bool.noConfusion (bad.symm.trans legal)



/-- The jump for Fibonacci's period has the same first decimal correction at
all depths from three digits on. The inductive step raises a unit to the tenth power. -/
theorem phase_seed (j : ℕ) (hj : 2≤j) :
    let Q:=10^(j+1)
    atIndex (Q*10) (periodStep j) = cut (Q*10) (Q*8,1+Q) := by
  induction j, hj using Nat.le_induction with
  | base =>
    dsimp only
    rw [← fast_eq];decide +kernel
  | succ j hj ih =>
    let Q:=10^(j+1)
    let p:=periodStep j
    have pos : 1<Q := by
      dsimp [Q];rw [pow_succ];have hp : 0<10^j := pow_pos (by decide) _;omega
    have f1 := congrArg Prod.fst ih
    have f2 := congrArg Prod.snd ih
    change (value p).1%(Q*10)=(Q*8)%(Q*10) at f1
    change (value p).2%(Q*10)=(1+Q)%(Q*10) at f2
    rw [Nat.mod_eq_of_lt (show Q*8<Q*10 by omega)] at f1
    rw [Nat.mod_eq_of_lt (show 1+Q<Q*10 by omega)] at f2
    let u:=(value p).1/(Q*10)
    let v:=(value p).2/(Q*10)
    have ex : value p=(Q*(8+10*u),1+Q*(1+10*v)) := by
      apply Prod.ext
      · have hh:=Nat.mod_add_div (value p).1 (Q*10)
        rw [f1] at hh
        change _=Q*(8+10*u)
        calc
          _ = Q*8+Q*10*u := hh.symm
          _ = _ := by ring
      · have hh:=Nat.mod_add_div (value p).2 (Q*10)
        rw [f2] at hh
        change _=1+Q*(1+10*v)
        calc
          _ = 1+Q+Q*10*v := hh.symm
          _ = _ := by ring
    let m:=Q*100
    have hd : m ∣ Q^2 := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_left Q (Nat.pow_dvd_pow 10 (by omega : 2≤j+1))
    have st : atIndex m p=cut m (Q*(8+10*u),1+Q*(1+10*v)) := congrArg (cut m) ex
    have h:=linear_jump hd st 10
    have eM : 10^(j+1+1)*10=m := by dsimp [m,Q];rw [pow_succ];ring
    have ep : periodStep (j+1)=p*10 := by simp [p,periodStep,pow_succ];ring
    dsimp only
    rw [eM,ep,h]
    change cut m (Q*(10*(8+10*u)),1+Q*(10*(1+10*v))) =
      cut m (10^(j+1+1)*8,1+10^(j+1+1))
    rw [show 10^(j+1+1)=Q*10 from pow_succ _ _]
    apply Prod.ext
    · change (Q*(10*(8+10*u)))%m=_
      rw [show Q*(10*(8+10*u))=Q*10*8+m*u by dsimp [m];ring]
      simp [cut]
    · change (1+Q*(10*(1+10*v)))%m=_
      rw [show 1+Q*(10*(1+10*v))=(1+Q*10)+m*v by dsimp [m];ring]
      simp [cut]

theorem phase_valid (j : ℕ) (hj : 2≤j) : validAt j=true := by
  apply List.all_eq_true.mpr
  intro t _
  rw [beq_iff_eq,fast_eq]
  apply linear_jump (Q:=10^(j+1)) (p:=periodStep j) (A:=8) (V:=1) ?_ ?_ t |>.trans ?_
  · rw [pow_two]
    exact Nat.mul_dvd_mul_left _ (by simp [pow_succ])
  · simpa only [Nat.mul_one] using phase_seed j hj
  · congr 1
    apply Prod.ext <;> dsimp <;> ring

end FibAffine

open FibSuffix FibRunner FibAffine OMA.S_oeis_a273003
namespace FibHost
def walkL (k w B M : ℕ) (book : List ℕ) (c : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Bool) (ss : List Stage) :
    ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec leaf (fun s _ rest r a b lo =>
    if B ≤ s.stride then decide (r < 500) || !(low k w 0 a) else
    let base := (a/s.power)%10
    let code := key (book[lo]?.getD 0) base
    visit (fun t =>
      let r' := r+s.stride*t
      if B ≤ r' then true else
      let d := (base+c*t)%10
      if t=0 then rest r a b d else
        let y := (s.jumps[t]?).getD (0,0)
        let u := a*y.1
        rest r' ((u+a*y.2+b*y.1)%M) ((u+b*y.2)%M) d
    ) 10 code) ss


theorem walkL_sound {k w B n : ℕ} (hn : 500 ≤ n) (hb : n < B)
    (good : low k w 0 (Nat.fib n) = true) (book : List ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Bool)
    (safe : covered k (slope (value n)) book = true) :
    ∀ fuel j r z : ℕ, j+fuel+1 ≤ w →
      (∀ h, j ≤ h → h ≤ j+fuel → validAt h = true) →
      n=r+periodStep j*z →
      (∀ r' z', n=r'+periodStep (j+fuel)*z' →
        leaf r' (atIndex (10^w) r').1 (atIndex (10^w) r').2 (digit (Nat.fib n) (j+fuel))=false) →
      walkL k w B (10^w) book (slope (value n)) leaf (levels (10^w) j fuel) r
        (atIndex (10^w) r).1 (atIndex (10^w) r).2 (digit (Nat.fib n) j) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro j r z _ _ eq final
    exact final r z eq
  | succ fuel ih =>
    intro j r z width ok eq final
    let M := 10^w
    let x := atIndex M r
    let Q := 10^(j+1)
    let p := periodStep j
    let t := z%10
    let lo := digit (Nat.fib n) j
    let c := slope (value n)
    have ht : t<10 := Nat.mod_lt _ (by decide)
    have cur := ok j (by omega) (by omega)
    have nxt := ok (j+1) (by omega) (by omega)
    have tenQ : 10 ∣ Q := by simp [Q,pow_succ]
    have qM : Q*10 ∣ M := by
      change 10^(j+1)*10 ∣ 10^w
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ (by omega)
    have qn : n=r+p*t+periodStep (j+1)*(z/10) := by
      calc
        n = r+p*(t+10*(z/10)) := by dsimp [p,t]; rw [Nat.mod_add_div,eq]
        _ = _ := by simp only [p,periodStep,pow_succ]; ring
    have exactDigit : digit (Nat.fib n) (j+1) = (x.1/Q%10+c*t)%10 := by
      have child :=
        congrArg Prod.fst (period (goodPeriod nxt) (r+p*t) (z/10))
      rw [← qn] at child
      have hc : Nat.fib n ≡ Nat.fib (r+p*t) [MOD 10^(j+1+1)] := by
        simpa only [atIndex,cut,first,Nat.ModEq] using child
      rw [digit_congr hc,nextDigit cur ht]
      have sr := same (m := 10) (dvd_trans tenQ (dvd_trans (dvd_mul_right Q 10) qM))
        tenQ cur eq
      have srx : slope x = c := slope_congr sr
      have sxr : slope x = slope (value r) :=
        slope_congr (smaller (dvd_trans tenQ (dvd_trans (dvd_mul_right Q 10) qM)))
      have dbase : x.1/Q%10 = (value r).1/Q%10 := by
        apply digit_congr (j:=j+1)
        change ((value r).1 % M) % 10^(j+1+1) = (value r).1 % 10^(j+1+1)
        exact Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact qM)
      change ((value r).1/Q+slope (value r)*t)%10=_
      rw [dbase,← srx, sxr]
      simp [Nat.add_mod]
    have loK : lo < k := (low_at good j (by omega)).1
    obtain ⟨newK,ordered⟩ := low_at good (j+1) (by omega)
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one] at ordered
    have included := covered_mem safe loK (Nat.mod_lt (x.1/Q) (by decide : 0 < 10)) ht
      (show lo ≤ (x.1/Q%10+c*t)%10 ∧ (x.1/Q%10+c*t)%10<k by
        rw [← exactDigit]; exact ⟨ordered,newK⟩)
    simp only [levels,walkL,stage]
    change (if B ≤ p then _ else _) = false
    split
    · rename_i stop
      have hz : z = 0 := by
        by_contra h
        have := Nat.mul_le_mul_left p (by omega : 1 ≤ z)
        change n = r+p*z at eq
        omega
      subst z
      simp only [Nat.mul_zero,Nat.add_zero] at eq
      subst r
      have hh : low k w 0 (atIndex (10^w) n).1 = true := by
        rw [low_congr (x := (atIndex (10^w) n).1) (y := Nat.fib n) ?_,good]
        change ((value n).1 % 10^w) % 10^w = _
        simp [first]
      simp [Nat.not_lt.mpr hn, hh]
    · apply Bool.eq_false_iff.mpr
      intro yes
      have hit := visit_congr yes t included
      have small : ¬ B ≤ r+p*t := by omega
      change (if B ≤ r+p*t then true else _) = true at hit
      rw [if_neg small] at hit
      have no := ih (j+1) (r+p*t) (z/10) (by omega) (fun h l u => ok h (by omega) (by omega)) qn (by
          simpa only [show j+1+fuel=j+(fuel+1) by omega] using final)
      by_cases hz : t=0
      · simp only [hz,Nat.mul_zero,Nat.add_zero,if_true] at hit no exactDigit
        change walkL k w B M book c leaf _ r x.1 x.2 (x.1/Q%10%10) = true at hit
        rw [← exactDigit] at hit
        exact Bool.noConfusion (no.symm.trans hit)
      · have step := shift M r (p*t)
        have ll : (((List.range 10).map fun i => fast M (p*i))[t]?).getD (0,0) =
            atIndex M (p*t) := jump_lookup ht
        simp only [hz, if_false] at hit
        change walkL k w B M book c leaf _ (r+p*t)
          (mul M x ((((List.range 10).map fun i => fast M (p*i))[t]?).getD (0,0))).1
          (mul M x ((((List.range 10).map fun i => fast M (p*i))[t]?).getD (0,0))).2
          ((x.1/Q%10+c*t)%10) = true at hit
        rw [ll, show mul M x (atIndex M (p*t))=atIndex M (r+p*t) from step, ← exactDigit] at hit
        exact Bool.noConfusion (no.symm.trans hit)



def casesPassL (k w B : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Bool) (st : List Stage) (books : List (List ℕ))
    (roots : List (ℕ × Pair)) : Bool := roots.all fun (r,x) =>
  let c := slope x
  walkL k w B (10^w) (books[c]?.getD []) c leaf st r x.1 x.2 (x.1/100%10)


theorem finish_linear {k w cap B l A V : ℕ} (split : w=2+cap+1+l) (enough : l≤2+cap+1)
    (jump : atIndex (10^w) (periodStep (2+cap)) =
      cut (10^w) (10^(2+cap+1)*A,1+10^(2+cap+1)*V))
    (books : List (List ℕ)) (bookOk : booksOk k books = true)
    (tests : casesPassL k w B (terminal k l B (periodStep (2+cap))
        (10^(2+cap+1)) (10^l) A V) (levels (10^w) 2 cap) books (candidates k w) = true)
    {n : ℕ} (hn : 500 ≤ n) (hb : n < B) (hd : IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => d < k) < w := by
  have width : 2+cap+1 ≤ w := by omega
  have cert : ∀ j, 2≤j → j≤2+cap → validAt j=true := fun j h _ => phase_valid j h
  by_contra! hc
  have good := prefix_of_counterexample hd hc
  let r := n%1500
  let x := atIndex (10^w) r
  have eq : n = r+periodStep 2*(n/1500) := (Nat.mod_add_div n 1500).symm
  have small := same (Nat.pow_dvd_pow 10 (by omega : 3≤w)) (dvd_refl _) (cert 2 (by omega) (by omega)) eq
  have digits : x.1 ≡ Nat.fib n [MOD 10^3] := by
    simpa only [atIndex,cut,first,Nat.ModEq,x] using congrArg Prod.fst small
  have high : low k 3 0 x.1 = true := (low_congr digits).trans (low_take good (by omega))
  have mem : (r,x) ∈ candidates k w := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨r,List.mem_range.mpr (Nat.mod_lt n (by decide)),?_⟩,high⟩
    simp [x,fast_eq]
  have yes := List.all_eq_true.mp tests (r,x) mem
  have sl : slope x = slope (value n) :=
    slope_congr (same (dvd_trans (by decide : 10 ∣ 1000) (Nat.pow_dvd_pow 10 (by omega : 3≤w)))
      (by decide : 10 ∣ 10^(2+1)) (cert 2 (by omega) (by omega)) eq)
  have dg : x.1/100%10 = digit (Nat.fib n) 2 := digit_congr (j:=2) digits
  have sb := List.all_eq_true.mp bookOk (slope (value n))
    (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 10)))
  have no := walkL_sound hn hb good _ _ sb cap 2 r (n/1500) width cert eq (fun _ _ e =>
    terminal_sound split enough hn hb e good jump)
  change walkL k w B _ _ (slope x) _ _ r x.1 x.2 (x.1/100%10) = true at yes
  rw [sl,dg] at yes
  exact Bool.noConfusion (no.symm.trans yes)


theorem passesCons {k w B : ℕ} {leaf : ℕ → ℕ → ℕ → ℕ → Bool} {st : List Stage}
    {books : List (List ℕ)} {root : ℕ × Pair} {rs : List (ℕ × Pair)}
    (one : casesPassL k w B leaf st books [root] = true)
    (rest : casesPassL k w B leaf st books rs = true) :
    casesPassL k w B leaf st books (root::rs)=true := by
  simp only [casesPassL, List.all_cons, List.all_nil, Bool.and_true] at one rest ⊢
  exact Bool.and_eq_true_iff.mpr ⟨one,rest⟩

end FibHost

open FibSuffix FibRunner
namespace FibChain

def powers (M : ℕ) (x : Pair) (i : ℕ) : Pair :=
  Nat.rec (cut M (0,1)) (fun _ y => mul M y x) i

theorem powers_ok (M p t : ℕ) :
    powers M (atIndex M p) t = atIndex M (p*t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change mul M (powers M (atIndex M p) t) (atIndex M p) = _
    rw [ih,shift,Nat.mul_succ]

def chain (M : ℕ) (st : List Stage) : ℕ → Pair → Bool :=
  List.rec (fun _ _ => true) (fun s _ rest j x =>
    decide (s.power=10^(j+1) ∧ s.stride=periodStep j ∧
      s.jumps=(List.range 10).map (powers M x)) &&
    rest (j+1) (powers M x 10)) st

theorem chain_ok {M : ℕ} (ss : List Stage) (j : ℕ)
    (ok : chain M ss j (atIndex M (periodStep j)) = true) :
    levels M j ss.length = ss := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb,hc⟩ := of_decide_eq_true parts.1
    have eqp : periodStep (j+1) = periodStep j*10 := by simp [periodStep,pow_succ]; ring
    have next := parts.2
    change chain M ss (j+1) (powers M (atIndex M (periodStep j)) 10) = true at next
    rw [powers_ok,← eqp] at next
    simp only [List.length_cons,levels,ih (j+1) next,List.cons.injEq,and_true]
    cases s with
    | mk power stride jumps =>
      dsimp at ha hb hc
      subst power; subst stride; subst jumps
      simp [stage, fast_eq, powers_ok]

end FibChain

open FibSuffix FibRunner FibAffine FibHost
namespace FibSlices

inductive Search where
  | tip (accept : Bool)
  | fork (keys : List ℕ) (child : ℕ → Search)

/-- Evaluate every branch. -/
noncomputable def full : Search → Bool :=
  Search.rec (fun b => b) (fun keys _ rec => keys.all rec)

theorem full_tip (b : Bool) : full (.tip b)=b := rfl
theorem full_fork (keys : List ℕ) (child : ℕ → Search) :
    full (.fork keys child)=(keys.all fun i => full (child i)) := rfl

/-- Check only failures with addresses in [L,U). A digit is attached to
each branch. Fully contained cells are checked directly. -/
noncomputable def part (L U : ℕ) : ℕ → Search → ℕ → Bool
  | 0,t,s => if L ≤ s ∧ s < U then full t else true
  | d+1,t,s =>
    if s+10^(d+1) ≤ L ∨ U ≤ s then true else
    if L ≤ s ∧ s+10^(d+1) ≤ U then full t else
    match t with
    | .tip b => if L ≤ s ∧ s < U then b else true
    | .fork keys child => keys.all fun i => part L U d (child i) (s+10^d*(i%10))

theorem bad_address (d : ℕ) (t : Search) (s : ℕ) (ht : full t=false) :
    ∃ x, s ≤ x ∧ x < s+10^d ∧ ∀ L U, L ≤ x → x < U → part L U d t s=false := by
  induction d generalizing t s with
  | zero =>
    exact ⟨s,by omega,by simp,fun L U l u => by simp [part,l,u,ht]⟩
  | succ d ih =>
    have pos : 0 < 10^d := pow_pos (by decide) _
    have up : 0 < 10^(d+1) := pow_pos (by decide) _
    cases t with
    | tip b =>
      refine ⟨s,by omega,by omega,?_⟩
      intro L U l u
      change b=false at ht
      simp only [part,show ¬(s+10^(d+1) ≤ L ∨ U ≤ s) by omega,if_false,l,u,and_self,if_true,full,ht,ite_self]
    | fork keys child =>
      change (keys.all fun i => full (child i))=false at ht
      obtain ⟨i,mem,neg⟩ := List.all_eq_false.mp ht
      have fail : full (child i)=false := Bool.eq_false_iff.mpr neg
      obtain ⟨x,l,u,no⟩ := ih (child i) (s+10^d*(i%10)) fail
      have digit : i%10 < 10 := Nat.mod_lt _ (by decide)
      have upper := Nat.mul_le_mul_left (10^d) (show i%10+1 ≤ 10 by omega)
      rw [Nat.mul_add,Nat.mul_one] at upper
      have ub : x < s+10^(d+1) := by rw [pow_succ]; omega
      refine ⟨x,by omega,ub,?_⟩
      intro L U left right
      simp only [part,show ¬(s+10^(d+1) ≤ L ∨ U ≤ s) by omega,if_false]
      split
      · exact ht
      · apply Bool.eq_false_iff.mpr
        intro yes
        exact Bool.noConfusion ((no L U left right).symm.trans (List.all_eq_true.mp yes i mem))

def holds (d : ℕ) (t : Search) (L U : ℕ) := ∀ x, L ≤ x → x < U →
  ∃ l u, l ≤ x ∧ x < u ∧ part l u d t 0=true

theorem single {d t l u} (h : part l u d t 0=true) : holds d t l u :=
  fun _ hl hu => ⟨l,u,hl,hu,h⟩

theorem union {d t a b c} (f : holds d t a b) (g : holds d t b c) : holds d t a c := by
  intro x l u
  by_cases h : x < b
  · exact f x l h
  · exact g x (by omega) u

theorem checked {d t} (h : holds d t 0 (10^d)) : full t=true := by
  cases bad : full t with
  | true => rfl
  | false =>
    obtain ⟨x,l,u,no⟩ := bad_address d t 0 bad
    obtain ⟨L,U,ll,uu,yes⟩ := h x l (by omega)
    exact Bool.noConfusion ((no L U ll uu).symm.trans yes)

theorem visit_list (f : ℕ → Bool) (l c : ℕ) : (decoded l c).all f=visit f l c := by
  induction l generalizing c with
  | zero => rfl
  | succ l ih =>
    by_cases hc : c=0 <;> simp [decoded,visit,hc,ih]

def wordTree (k : ℕ) (test : ℕ → Bool) (len : ℕ) : ℕ → ℕ → ℕ → Search :=
  Nat.rec (fun _ _ v => .tip (test v)) (fun l rest lo p v =>
    if k=lo+1 then .tip (test (v+p*(lo*ones (l+1)))) else
      .fork (List.range (k-lo)) fun t => rest (lo+t) (p*10) (v+p*(lo+t))) len

theorem word_full (k : ℕ) (test : ℕ → Bool) (l lo p v : ℕ) :
    full (wordTree k test l lo p v)=words k test l lo p v := by
  induction l generalizing lo p v with
  | zero => rfl
  | succ l ih =>
    by_cases h : k=lo+1
    · simp only [words,wordTree,h,if_true,full_tip]
    · simp only [words,wordTree,h,if_false,full_fork]
      apply List.all_congr rfl
      intro i
      apply ih

def termTree (k l B p Q H A V r a b lo : ℕ) : Search :=
  let D:=((a+b)*A+a*V)%H
  let g:=factorGuess D
  let E:=inverseGuess H (D/g)
  if g=0 ∨ H*p < g*B ∨ (D*E)%H ≠ g%H then .tip false else
    wordTree k (rejects B r p H (a/Q) D g E) l lo 1 0

theorem term_full (k l B p Q H A V r a b lo : ℕ) :
    full (termTree k l B p Q H A V r a b lo) = terminal k l B p Q H A V r a b lo := by
  dsimp only [termTree,terminal]
  split
  · rfl
  · apply word_full

def walkTree (k w B M : ℕ) (book : List ℕ) (c : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Search)
    (ss : List Stage) : ℕ → ℕ → ℕ → ℕ → Search :=
  List.rec leaf (fun s _ rest r a b lo =>
    if B ≤ s.stride then .tip (decide (r < 500) || !(low k w 0 a)) else
    let base:=(a/s.power)%10
    let code:=key (book[lo]?.getD 0) base
    .fork (decoded 10 code) fun t =>
      let r':=r+s.stride*t
      if B ≤ r' then .tip true else
      let d:=(base+c*t)%10
      if t=0 then rest r a b d else
        let y:=(s.jumps[t]?).getD (0,0)
        let u:=a*y.1
        rest r' ((u+a*y.2+b*y.1)%M) ((u+b*y.2)%M) d) ss

theorem walk_full (k w B M : ℕ) (book : List ℕ) (c : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Search)
    (ss : List Stage) (r a b lo : ℕ) :
    full (walkTree k w B M book c leaf ss r a b lo) =
      walkL k w B M book c (fun r a b lo => full (leaf r a b lo)) ss r a b lo := by
  induction ss generalizing r a b lo with
  | nil => rfl
  | cons s ss ih =>
    simp only [walkTree,walkL]
    split
    · rfl
    · rw [full_fork,← visit_list]
      apply List.all_congr rfl
      intro t
      split <;> try rfl
      split <;> apply ih

def taskTree (k w B : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Search) (ss : List Stage)
    (books : List (List ℕ)) (root : ℕ × Pair) : Search :=
  let (r,x):=root
  let c:=slope x
  walkTree k w B (10^w) (books[c]?.getD []) c leaf ss r x.1 x.2 (x.1/100%10)

theorem task_ok {k w B l p Q H A V : ℕ} {st : List Stage} {books : List (List ℕ)} {root : ℕ×Pair}
    (h : full (taskTree k w B (termTree k l B p Q H A V) st books root)=true) :
    casesPassL k w B (terminal k l B p Q H A V) st books [root]=true := by
  rcases root with ⟨r,x⟩
  simpa only [taskTree,walk_full,term_full,casesPassL,List.all_cons,List.all_nil,Bool.and_true] using h


/-- The endpoint and proof for the portion of a rooted search already checked. -/
structure Prefix (d : ℕ) (t : Search) where
  stop : ℕ
  valid : holds d t 0 stop

def emptyPrefix {d : ℕ} {t : Search} : Prefix d t :=
  ⟨0, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

def addInterval {d : ℕ} {t : Search} (prev : Prefix d t) (stop : ℕ)
    (ok : part prev.stop stop d t 0=true) : Prefix d t :=
  ⟨stop, union prev.valid (single ok)⟩


end FibSlices


open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices

namespace LowTwo
def books : List (List ℕ) := [[800577542767754105668385,800577542767025984634880],[117427129138834772525880893999174264962790998214700983891086408004641144922583039675553743470699902799458598945,7045627748330043631812135144042052308198162841174459091615442366110013991270409579382631266156508922331004930],[267733854436460490501496026273002335397296395452329141463119118786086568592655775596971557991289471905550041185,267733854436216987979401042523609302691336101025296085972158271470747955302331757911971766684533118966463201280],[312356163509094970246246717629396481642343096236559097112539817905801276144875549888639261929070538475748458625,11742712913873438113519262288131505222453472512603092965883904535163000977620082799490598257308747469969948680],[347584302250843443808959644481270057198648761155050877364942095259026044141504987987874168336741538796654297185,347584302250527317727643349789075593784715102057353863523137154416611011580232631616482304840407273809672929280],[1218647425990703377020754538550162745435640938273858303056117932424645743047985,1218647425989595023643487785187413187921690468192020663985216126722353324359680],[307659078343651967155227917940564115966549092633834088553993213905890883053379577544451498718351786054766297185,307659078343372152853522278719770367831511115618387719880320238159259609768287348555647256038666548913928929280],[272430939602121364270178857866352496769265910162095658226246610916751446162137687754991310818433861748848066625,16439798079438192465585579106355986096479768510574755030629442095586114170546995287921258390222141247167922180],[387509526158034920462691536148831837767901458336555824455816190378830358602228789935354109063803852945870553185,387509526157682482601764585985236658924890116650445497431299121105122666046188222260157794194540703757138657280],[396903696489102485542782461450222451607740650458294742045282168006530206531466135419712640346738989461388918945,21136883244981586947292706250445439010735078182003388904897904264639101156896668508029225381374379794806865930]]
def root0 : ℕ × Pair := (0,0,1)
def root1 : ℕ × Pair := (322,8801063578447437644962364569698707634360652047981718378070013667111,5439356428629292972296177350244602806380313370817060034433662955746)
def root2 : ℕ × Pair := (750,2461757021582324272166248155313036893697139996697461509576233211000055607912198979704988704446425834042795269603588522245550271050495783935904220352228801000,1521449511381584848252156602011488467821488310379786566556191516688856451447942006061924752830885523311222803138267352580566710331756138759882109079779505749)
def starts : List (ℕ × Pair) := [root0,root1,root2]
def L90 : List Stage := []
def L89 : List Stage := ⟨10^90,15*10^89,(List.range 10).map (powers (10^182) (10^90*0x2ed604e7b62f61a79cf47852603425795893ea75cdbcf769c68fbcd3db0177f9155025f52ec52,1+10^90*0x1ae673a0d122185bb7350e20e4ca4d614390ece9c8adba7ab2ae8636127f44037557ed05689d7))⟩ :: L90
def L88 : List Stage := ⟨10^89,15*10^88,(List.range 10).map (powers (10^182) (10^89*0xf33322e0f8a07f41d89a490f9283a90d647ff2d3042b0f8d9f6400d3db0177f9155025f52ec52,1+10^89*0x4ae2f797cf4a37c09b39419e7d15bbc63e28d88ea48a3b94191bff26127f44037557ed05689d7))⟩ :: L89
def L87 : List Stage := ⟨10^88,15*10^87,(List.range 10).map (powers (10^182) (10^88*0xe5f90af6b035c054cec700dfe82f327ac352285323cb1b600f1e6a6d3db0177f9155025f52ec52,1+10^88*0x97a3b5e2cc2af8fd761372b998bed119318e30745d1c3e8f635a91e3e127f44037557ed05689d7))⟩ :: L88
def L86 : List Stage := ⟨10^87,15*10^86,(List.range 10).map (powers (10^182) (10^87*0x47e6d877717a7fb17c6604356c403eb40bb348f8812ef2c881781692d3db0177f9155025f52ec52,1+10^87*0x3ca330fa1bc15df86984bd78349ff45e223ba696319041a778cc6d075a127f44037557ed05689d7))⟩ :: L87
def L85 : List Stage := ⟨10^86,15*10^85,(List.range 10).map (powers (10^182) (10^86*0x406b584d287e6d23c93a5a9713be87f2cede9c9cfa4f484a78a348a9ad3db0177f9155025f52ec52,1+10^86*0x374932da031cfeb26b5756e06669fb9780842aa386001ca4a66eb089310127f44037557ed05689d7))⟩ :: L86
def L84 : List Stage := ⟨10^85,15*10^84,(List.range 10).map (powers (10^182) (10^85*0x30f865991794fab0c1aaa1683ef7cb84d78877d3e552375b1bf309fafad3db0177f9155025f52ec52,1+10^85*0x1d3edbc14f66185dc38e57e344efb169fd6e4f96b2be4c9e4753bc60576f127f44037557ed05689d7))⟩ :: L85
def L83 : List Stage := ⟨10^84,15*10^83,(List.range 10).map (powers (10^182) (10^84*0x23d516bdae7d837d4d2616fc4f487cec6f33e46498ce2432114ba196f5ad3db0177f9155025f52ec52,1+10^84*0x2d635f6a2d88ef8fd8ead86661c2dd9dffcff9696f449698b33f24c8ae978927f44037557ed05689d7))⟩ :: L84
def L82 : List Stage := ⟨10^83,15*10^82,(List.range 10).map (powers (10^182) (10^83*0xb0485cfd06466194ad0de9b09233a25e2456e0441c8b95103d133c9621ad3db0177f9155025f52ec52,1+10^83*0x15f3e8194a157da859565c0f2e84e0fbe5957d22b7cd37bf26a2c31c576b46527f44037557ed05689d7))⟩ :: L83
def L81 : List Stage := ⟨10^82,15*10^81,(List.range 10).map (powers (10^182) (10^82*0x1125ca98694fd06851ea389ad069c205b15e7064758cbecf195e77667d49ad3db0177f9155025f52ec52,1+10^82*0x1041b2e841c93cb237fcb43ba1118b8923cc71616c7bd977692419323b9ea7b27f44037557ed05689d7))⟩ :: L82
def L80 : List Stage := ⟨10^81,15*10^80,(List.range 10).map (powers (10^182) (10^81*0x236f77bdfe134d535d11bd5f9e75b5907f9efe85900969815c671f950c59ad3db0177f9155025f52ec52,1+10^81*0x92eac50a6d4603c1168ae98ce850b51800d6abecb9fedf7aaa13aac39dabd64a27f44037557ed05689d7))⟩ :: L81
def L79 : List Stage := ⟨10^80,15*10^79,(List.range 10).map (powers (10^182) (10^80*0x5da75937c7b2a56c6d96b3ae00231d0f0f3cb68ddd6fec1364f1bae21c159ad3db0177f9155025f52ec52,1+10^80*0x17eca1eb3f307900f4f6a3314c3b47acab1f32dc5f135a77e5a562848a01f3aaba7f44037557ed05689d7))⟩ :: L80
def L78 : List Stage := ⟨10^79,15*10^78,(List.range 10).map (powers (10^182) (10^79*0x30b723639125571da8fe0a6822ee349e445b188673eb2ed3036b65db410ed9ad3db0177f9155025f52ec52,1+10^79*0x3d181cdbc12a1aca19a0b1253801bb8538e3b7b4793ffc298ad7ee7455703ac4b567f44037557ed05689d7))⟩ :: L79
def L77 : List Stage := ⟨10^78,15*10^77,(List.range 10).map (powers (10^182) (10^78*0x30b723639125571da8fe0a6822ee349e445b188673eb2ed3036b65db410ed9ad3db0177f9155025f52ec52,1+10^78*0xffa5a1e89d692e87ca7d27d161fcc88db2e26b7752ba49eb45c75da8e073a3ec1cc7f44037557ed05689d7))⟩ :: L78
def L76 : List Stage := ⟨10^77,15*10^76,(List.range 10).map (powers (10^182) (10^77*0x1683a6ffc3a9c75408c6bb9ca5a884ff8f0a2897ef49198d6dd77cb2b0e416d9ad3db0177f9155025f52ec52,1+10^77*0x1a862162c2f87a13643b84e9c255845a2b446b470251430f76d47826c5845e61a340b7f44037557ed05689d7))⟩ :: L77
def L75 : List Stage := ⟨10^76,15*10^75,(List.range 10).map (powers (10^182) (10^76*0xd9d959c80c8150b9120af65c3ff96c6f49cceeb2c4926f4938971412fe369cd9ad3db0177f9155025f52ec52,1+10^76*0xe71bc21a0b46e8f4ca13f94f0733a695579de31e04f4012e979526656f64fe4168c44ff44037557ed05689d7))⟩ :: L76
def L74 : List Stage := ⟨10^75,15*10^74,(List.range 10).map (powers (10^182) (10^75*0x87b32559ae4ecaeab6eb541d8472276cc9568abbf196fc89f2412fdd6036fd8d9ad3db0177f9155025f52ec52,1+10^75*0xa39e87038f64ea05e482d504d07671a095ac11f74ed7cadc436aac808f5e32b0afc84abf44037557ed05689d7))⟩ :: L75
def L73 : List Stage := ⟨10^74,15*10^73,(List.range 10).map (powers (10^182) (10^74*0x3efbadeea181102925725113e07a479c4268535fce09e5fd9723d13a6b967660d9ad3db0177f9155025f52ec52,1+10^74*0x115f2bc3b83310e1f3ab36dbf3a6da772a115217338bac4d415e1928d55f5c8febf1b181f44037557ed05689d7))⟩ :: L74
def L72 : List Stage := ⟨10^73,15*10^72,(List.range 10).map (powers (10^182) (10^73*0xabfca520aeb9571e197988b7f0e091e72e0e28c7ebead26787234db396bc8370d9ad3db0177f9155025f52ec52,1+10^73*0x19edc2c0c7f488cfdbd6e1bf24f5e55b50718cfc9ae3eda690e8402e153acbc16cf3d6930f44037557ed05689d7))⟩ :: L73
def L71 : List Stage := ⟨10^72,15*10^71,(List.range 10).map (powers (10^182) (10^72*0x4ee064d1532ec1cafa1c1b52094df78d462887ed916b40e8ae71e2a6f46390610d9ad3db0177f9155025f52ec52,1+10^72*0xe1fb7dff278f7898cf66c8070cdba4c84b562bc5a1cfec09f395f4d94106a5a0de5f82ec2744037557ed05689d7))⟩ :: L72
def L70 : List Stage := ⟨10^71,15*10^70,(List.range 10).map (powers (10^182) (10^71*0x84ab27fbbcb0df43bd9a36e963ccbe88a088de94dc1a491ab02684086dd6d054d0d9ad3db0177f9155025f52ec52,1+10^71*0x10d930e500f19601c0b90f44c17b281f2b76a24cc9ca2661117b94282045ca02cf69b714284344037557ed05689d7))⟩ :: L71
def L69 : List Stage := ⟨10^70,15*10^69,(List.range 10).map (powers (10^182) (10^70*0x22e76ed974054b47096d6684243dc50bd4908a83390d0e49881a48241be63735b50d9ad3db0177f9155025f52ec52,1+10^70*0x51c83911a31aa37d7fe86b4c357405d671012c10565dd3982070145a42656cd660113fd5e17944037557ed05689d7))⟩ :: L70
def L68 : List Stage := ⟨10^69,15*10^68,(List.range 10).map (powers (10^182) (10^69*0x34145815d0ad87afb20be430ac85af72e9080248ccbe371d570e684cf92ede8e1e50d9ad3db0177f9155025f52ec52,1+10^69*0x71769136e8148e3ee30fc8310a77f450e5d0890760b0ae53a6215fd2af48972644c2200b60d9844037557ed05689d7))⟩ :: L69
def L67 : List Stage := ⟨10^68,15*10^67,(List.range 10).map (powers (10^182) (10^68*0x373b656098dc9840b4a55749242241901c2219812c5b2decf14387cd4ea818cf6d050d9ad3db0177f9155025f52ec52,1+10^68*0x66adc1b20b6c023848a1dfabb6f12c1f0a5d3861d6c5103c861dff424cbde6232efef07a661201c4037557ed05689d7))⟩ :: L68
def L66 : List Stage := ⟨10^67,15*10^66,(List.range 10).map (powers (10^182) (10^67*0x373b656098dc9840b4a55749242241901c2219812c5b2decf14387cd4ea818cf6d050d9ad3db0177f9155025f52ec52,1+10^67*0x3d75f70179f491dbcd31e0f8bc2606594127f144ed2a9dc971d70b50d5f775d23cfa405202adf3f84037557ed05689d7))⟩ :: L67
def L65 : List Stage := ⟨10^66,15*10^65,(List.range 10).map (powers (10^182) (10^66*0x856506041f1a28f25b15d403d1a2e49753ae20ffa1abed1294a2cbb2129f6ccd52a050d9ad3db0177f9155025f52ec52,1+10^66*0x8689098783d839bc126f0833a9f9fdaf313f086a0491864a0d5afaeb8ce42322bfa4e20ca5826f8e4037557ed05689d7))⟩ :: L66
def L64 : List Stage := ⟨10^65,15*10^64,(List.range 10).map (powers (10^182) (10^65*0x175cd0079de8c6ef5661db1331f5a4bacbba2a0633c024282c4eb2ac0deb6cc71d763050d9ad3db0177f9155025f52ec52,1+10^65*0xbdf902f7232294dd4d99578cd93e327d252834a3fdff6af7305a0659e4c0b18f932878bd28297af1d4037557ed05689d7))⟩ :: L65
def L63 : List Stage := ⟨10^64,15*10^63,(List.range 10).map (powers (10^182) (10^64*0xafa399679f2946c49be45363103b064ed3bab9538f35f05cd7d1c72e723b7076890df050d9ad3db0177f9155025f52ec52,1+10^64*0x26e523c61e5b5b9f9e063d210031f405335b0dff43875e657aad0eaa4b77004294220e36664be69bdec037557ed05689d7))⟩ :: L64
def L62 : List Stage := ⟨10^63,15*10^62,(List.range 10).map (powers (10^182) (10^63*0x2ab3a38a7a3559b8b839739c29fccf63c43bc9700156943b71386b6366b462769efb27050d9ad3db0177f9155025f52ec52,1+10^63*0x7707252053ee373f26ae0630b68a396e17449282191b0a259e0ce25a805ce23b9c7d8487aa8466e80588037557ed05689d7))⟩ :: L63
def L61 : List Stage := ⟨10^62,15*10^61,(List.range 10).map (powers (10^182) (10^62*0x343cefc5e80ba9e2f8240fb917a50d646c33eb3cd9306c6786e8320dfdbd52052ef5c2f050d9ad3db0177f9155025f52ec52,1+10^62*0x4c600aa33f51b2dab508338ee08ab197df54a12787086729458a87f9d3a9143cc77e521b1b1545e27d97e037557ed05689d7))⟩ :: L62
def L60 : List Stage := ⟨10^61,15*10^60,(List.range 10).map (powers (10^182) (10^61*0x1c0ca9c2feb4e4c1e5d27d3b3bfcf10d5ebb5606ba2088586058d8ccc384db0f3572646f050d9ad3db0177f9155025f52ec52,1+10^61*0x2f568d892caab41c9f437ef7093bbec0c1e47245d669d3db7679b019f3b953ca0f3963eb02b202c3ae3b7d037557ed05689d7))⟩ :: L61
def L59 : List Stage := ⟨10^60,15*10^59,(List.range 10).map (powers (10^182) (10^60*0xf4ea240cf87d557a61108c684ff3eaef7076221c4ff6b6150d9b466ccb8bcef9736cec9f050d9ad3db0177f9155025f52ec52,1+10^60*0x1eae6c16ce9f314ba50c390d8ed7298886b236082671bc10688969296860d239b519f493a57987a9aa21216837557ed05689d7))⟩ :: L60
def L58 : List Stage := ⟨10^59,15*10^58,(List.range 10).map (powers (10^182) (10^59*0xe3f875da50276e1e79cd1756677479ce1818524318bb3559db649b1a4a5a6fa522645360b050d9ad3db0177f9155025f52ec52,1+10^59*0x1097d589dfca66a69f8b1fed1d180a3725ddaf5e1c5c80ae4f6f78ed7bb92a8922e58548c1e015ecfceda78c437557ed05689d7))⟩ :: L59
def L57 : List Stage := ⟨10^58,15*10^57,(List.range 10).map (powers (10^182) (10^58*0x81e191967cdd56dfe4ac8665624abad671fc8395a74037f4f4ae35f5ddc725d1a2897d4cde050d9ad3db0177f9155025f52ec52,1+10^58*0xc0c7ba1e36ef21b958065598061bce7026b74de6d6a0d37b29f38b3f53bd205214384fa2eb5422786d2869b1a37557ed05689d7))⟩ :: L58
def L56 : List Stage := ⟨10^57,15*10^56,(List.range 10).map (powers (10^182) (10^57*0x819de505c6376b8ef1a219fd214d2a1684c1e18b345d82e7a9ed3f8e9e6fe5d70456c71a0b0c50d9ad3db0177f9155025f52ec52,1+10^57*0x7a1ca826e2368038d2f53507454dea0da2de8f9d5a4403a046b65ad58cdb658611533868da3d956ecc52e49e8937557ed05689d7))⟩ :: L57
def L55 : List Stage := ⟨10^56,15*10^55,(List.range 10).map (powers (10^182) (10^56*0x27c3c3a7c5e9b2b2bfeca8e777f1450fb1c4ba5279feab00307e355e1fe73f6dffb17222f460f50d9ad3db0177f9155025f52ec52,1+10^56*0x40f576e3f0929f753839e7fc4eda1d778e0c51eba9798d8311750c09bb4ad809e05719882fb58b75c534621387ab7557ed05689d7))⟩ :: L56
def L54 : List Stage := ⟨10^55,15*10^54,(List.range 10).map (powers (10^182) (10^55*0x290fdf656fd77463e8c7fa6e2de81245deff166ea5347532ced2b53276ebc30af36bece83aafee10d9ad3db0177f9155025f52ec52,1+10^55*0x3462c45a20917aa0d38dae479864a760f996228da748f3380222427bb42a062346e5299ff614ac345a7a5e7414ac77557ed05689d7))⟩ :: L55
def L53 : List Stage := ⟨10^54,15*10^53,(List.range 10).map (powers (10^182) (10^54*0xa99dc4e4273d9bb0c2f7102d200007392bff1136f93e73f4ddd53792912f002f4a02c12176905940d9ad3db0177f9155025f52ec52,1+10^54*0x227cda90d73feb88556e1df00893d747ec826c63f65ef2c367bd5f9e24d78c67c36c106b49715e3b273e4adaf9117d7557ed05689d7))⟩ :: L54
def L52 : List Stage := ⟨10^53,15*10^52,(List.range 10).map (powers (10^182) (10^53*0x1e709fcf87a63113bedcbe765f8bd9e3152c4dddc8b9e527b201e976e2d4a10bdafc9fc0eba41f3ecd9ad3db0177f9155025f52ec52,1+10^53*0x13d73f0b160a723589cd66f075545e4e9061cb53cdece10ae95d7099bbaa98ab1b8fcd095a9a686e11dcd5b59bea55c7557ed05689d7))⟩ :: L53
def L51 : List Stage := ⟨10^52,15*10^51,(List.range 10).map (powers (10^182) (10^52*0xdad7fe90b4f0e4777d44e057e54044bce10ba291a5fd60eecb6c7fdb35bcbb7b1b805e2a44de08d94fd9ad3db0177f9155025f52ec52,1+10^52*0x4fa00a606e831ad5afaf87cca0398fae25931e7ddc5732bd377878f9f8a995609d98532438e122ea8c1a876999f3425f557ed05689d7))⟩ :: L52
def L50 : List Stage := ⟨10^51,15*10^50,(List.range 10).map (powers (10^182) (10^51*0x82cffe2d9364e65c7aeb2b5ee0cd8c40b3553dbcc7b1566d3b78c490fbeb784869fba4e99ff606ead8699ad3db0177f9155025f52ec52,1+10^51*0x187f9b2f8988307543db69cc5b29cb10ea72702abd17a4451fa989057fd9fbdcebfedce40b10b9965284d7f95335a8d3b557ed05689d7))⟩ :: L51
def L49 : List Stage := ⟨10^50,15*10^49,(List.range 10).map (powers (10^182) (10^50*0x3f67460ee3d479f38ebb6b0f459bbf1ccae474f0034f5a75fd6447ae9e2e15a8c7e63faf51825618a7f7c9ad3db0177f9155025f52ec52,1+10^50*0x40e3042938752446609f849632b1a00c132862f3234ec1843db1058078e67b0fa2633d2d9adfb4eef20210feccc2b1ae51557ed05689d7))⟩ :: L50
def L48 : List Stage := ⟨10^49,15*10^48,(List.range 10).map (powers (10^182) (10^49*0x5c2d76510ca3cba7e15d81b87f49872c9d797f2a4c7beb105c5a2d168d936c707eef4c3f908f128d8e4ff5ad3db0177f9155025f52ec52,1+10^49*0x237ae5379495c4f74df1c28c31575789dc3ac35058ff62866cca5d444a820d81e4a527ad106de451f263e375852510731a0557ed05689d7))⟩ :: L49
def L47 : List Stage := ⟨10^48,15*10^47,(List.range 10).map (powers (10^182) (10^48*0x1b87db0ced857d346d29231840c6743ec785d6e1c2483890c22823d43e913a2f990f6f1210f03ccd13d84bb8ad3db0177f9155025f52ec52,1+10^48*0x1eda573ebccf6f0a0a5ec45e5cf07d205c25232cac2d80520032dee31c8bf7355e20ab8f73e0df414d11fdf57adfac0fbec1d57ed05689d7))⟩ :: L48
def L46 : List Stage := ⟨10^47,15*10^46,(List.range 10).map (powers (10^182) (10^47*0x105ab821787354558f9405b826aa6b51d36864cc66f65cdd131c911f5db270fcd9244d728bd4e6484b3e865476d3db0177f9155025f52ec52,1+10^47*0x4357aaa16aa94992587ef53b00b4f7491841c7ac69e37749e0af0021e4889a13213cc64dd53b46ae6ebed0f144ba9b9099ab957ed05689d7))⟩ :: L47
def L45 : List Stage := ⟨10^46,15*10^45,(List.range 10).map (powers (10^182) (10^46*0xd7fbd72303198b002456e663786a34d0c457f36b4c2413c1feb703f265f8b670b2d3201371737935edbe88e7e9d3db0177f9155025f52ec52,1+10^46*0x1fedf33b4221f5c429c76ee6d062c4289195e173f5d03302004febe08eb7de55e0b6fb951dbb71028a61d9f82ca83b383e2c2f57ed05689d7))⟩ :: L46
def L44 : List Stage := ⟨10^45,15*10^44,(List.range 10).map (powers (10^182) (10^45*0x870dc05ff6b14cc1f19e4696152d2e0649c72dfc3f67323663f9a767b8262f67690a8434739d38a79bebab1e44493db0177f9155025f52ec52,1+10^45*0x2bede453e8c664cf347679070cc0ce9413d5a4c8c3f396e49fc6d8be8e569267c7361a08dd32d288d13f5f6e57aab1691c36dee57ed05689d7))⟩ :: L45
def L43 : List Stage := ⟨10^44,15*10^43,(List.range 10).map (powers (10^182) (10^44*0x41b53ec98aa251ecdacfd32c417030dfe533c417e846ff633848dc433fef09d0a86d2f4f1ac23ff4aa43610e7626c3db0177f9155025f52ec52,1+10^44*0x4980d89e1d8b0715dc2fb17dfce220cec1a75a844a9626f6ad5d16797aa4fc91bcbaac82c7f22611923716727491cf94dea5ae7d7ed05689d7))⟩ :: L44
def L42 : List Stage := ⟨10^43,15*10^42,(List.range 10).map (powers (10^182) (10^43*0x1e7f84529daf4c651805fcaad5829ddbea08371d65bdb894e3542323f65586ae0c8472c8718f61e2b18d410ccd3c52fdb0177f9155025f52ec52,1+10^43*0x2dc8e688b5a060676ff2fe603dde3e6719b834f165b626b7bb3f7c5e5c2cf434b7ce4bbdf3a3d3f0cbc75ae316cc0418ffa54a5cd97ed05689d7))⟩ :: L43
def L41 : List Stage := ⟨10^42,15*10^41,(List.range 10).map (powers (10^182) (10^42*0xcefc40101e14a591912b5e6ad82150b872fec0c473d0b8c5a35351e6f7c4ede7660a7a1d0f9cf907bdbdaa1eae41102db0177f9155025f52ec52,1+10^42*0x11806d5bfe7f3ad3a460b006b787f469dd567e4bc034782b49ca967e86a236d4c22e3b27481095d12d96d55ae689d494523ec5ad4af7ed05689d7))⟩ :: L42
def L40 : List Stage := ⟨10^41,15*10^40,(List.range 10).map (powers (10^182) (10^41*0x55439940e9c2857faa3b393e24d4bec4d09e20addfa724b33a234eb02563d5435e5f62c7936fd2ccc9895304a6124f359b0177f9155025f52ec52,1+10^41*0x10a26fa5868f53f8e92b42f1896eb7af861b9d4ee7a7a3020fcfdfc7e369c6e362da7e3c9163645433ad908a542f66e80f8df37613de7ed05689d7))⟩ :: L41
def L39 : List Stage := ⟨10^40,15*10^39,(List.range 10).map (powers (10^182) (10^40*0x8477d09ba9922120990184827e6b15c06a3fb9c80613948c6fee3555aaf644b8eb9ceeff4f2df37458169c76c09392bfdcb0177f9155025f52ec52,1+10^40*0x94101a6365aeec80f9d2dc75ae01e20cd516bf7e4ef3dba3f7186c65a8688d84b3f14250ac8ac7dcd50c8c58f23fcf903e188dc59a2ffed05689d7))⟩ :: L40
def L38 : List Stage := ⟨10^39,15*10^38,(List.range 10).map (powers (10^182) (10^39*0x46bf94c439c8af855d171fc2d2e29c19a809007bebd200679940d3055d944f963568bfe32a90cd8f20343124befd6a3351b70177f9155025f52ec52,1+10^39*0x7fa12746e93d233fec8d744b0cec545f4a56bee95b967d34b3b7e16a0d81c845cd3d192f6ba4c8074668463aa292270e3dd20039a5ad1bed05689d7))⟩ :: L39
def L37 : List Stage := ⟨10^38,15*10^37,(List.range 10).map (powers (10^182) (10^38*0x3e8b9159af25ef7e03c34786f5fd15dd41a99067f4eb44e63c68b75e2390c51c37aa8baeaf8ba13d75e0e6b750a0f377da1ea0177f9155025f52ec52,1+10^38*0xae851cd28572b79de2a3c49622f986c9825a37cdfba189bfe96ecbae94cd0d38e6b9623a18680fc458c162cf4a0bad785fb5f28fc6e151ed05689d7))⟩ :: L38
def L36 : List Stage := ⟨10^37,15*10^36,(List.range 10).map (powers (10^182) (10^37*0x1753044c2d255a53ebe4151f7fb496411413b28c5145cf234f932efe5e1f031e7830593542c178d015f95aec0a527d798b2cf4c177f9155025f52ec52,1+10^37*0x100a3ffdf746733224f56ac48e934bcd20272197b812c737b835fce62010fb5a3ec0e5df8b446c6f47ad51ccd52dbe30f32196b79863ccf0ed05689d7))⟩ :: L37
def L35 : List Stage := ⟨10^36,15*10^35,(List.range 10).map (powers (10^182) (10^36*0x1657c309bafa951a8c5a093a22b1a80fdd3ff416381bf883bacb844517b8ce8efd27b2abbfee4758cea886bafe2dae4fa344562f177f9155025f52ec52,1+10^36*0x29b7ac415b7aa79a6cd482fd1cf4a0e17dc005e7efc987413c74790c0bc439d38f7896793ff8d454cc5c27cb9e91c4e111efb6a34c737e1a6d05689d7))⟩ :: L36
def L34 : List Stage := ⟨10^35,15*10^34,(List.range 10).map (powers (10^182) (10^35*0x9d2dd7388453c8b262d711ea43910bd60e4a0e5eb1aa4564c0ec381455c08a63890724c4a9d4e17d1e9f36a3467949417a69a1c5d77f9155025f52ec52,1+10^35*0x12389fee80a2614e86b6c24f050b287e2e1f3b8d02258b68bf62b257f188e1231ff8986a9977669a28a65d0aafbb4b7c3ccab4c90744db76382d05689d7))⟩ :: L35
def L33 : List Stage := ⟨10^34,15*10^33,(List.range 10).map (powers (10^182) (10^34*0x24c4268ca19f84ecbecc53fc3130c12a2f72aaa1dd18a00f890b57b82a5bc724f886734e25a0b8a8768c0945d116fcd5d7f1fc3cf077f9155025f52ec52,1+10^34*0x4bc0f65a5c15a5be74c617c285ca84d98142b081e5fd0c9282e90858dab65da709ef0cf38eadf2ab9b422b1d560c68b264639baa405db2a8a18d05689d7))⟩ :: L34
def L32 : List Stage := ⟨10^33,15*10^32,(List.range 10).map (powers (10^182) (10^33*0x610ed9a60f38475f4bbf6266b4e89556ac63f1a5e9f8743522269ed786518ac37cd0f0416f72565ff61a1f996cd2aa965dc6d9e7fd337f9155025f52ec52,1+10^33*0xc5b9a41a7a0f52aee7e19dba4b1b635d51049b9ece10ef684d52cabb9b253036b063e9c905543f8a10101082faacdac840e8d9ba8f402e94127d05689d7))⟩ :: L33
def L31 : List Stage := ⟨10^32,15*10^31,(List.range 10).map (powers (10^182) (10^32*0x134f124ad39625e5421acabd47e8305747c962e6fb9cf6f7e79ce9334d81134551a111462981e522a1f09509cf09ef2daefb316a5ca767f9155025f52ec52,1+10^32*0x37dadfe6a54d7bf8176d4bff046c6002c9d4855ae55123935ce7e6297866496d8e12e36be7f4bdd0b0500ff40cf28525c3ab05421deb953af86a9505689d7))⟩ :: L32
def L30 : List Stage := ⟨10^31,15*10^30,(List.range 10).map (powers (10^182) (10^31*0x115e0ddf4c01d01b81195592ddb726968bbed15a058bc939a8b5fc5bc44f930ca5baa2d355389d9845bbb0777dcdb76da86c09ee4b87653f9155025f52ec52,1+10^31*0xc311fc0f6d4c9c8411e8811b5074009a027d2507e97ed8f79e786c9eacae471d8db1d10f3776baa0bdd660f7c39941eed7fb504cc4fe5d55cf403105689d7))⟩ :: L31
def L29 : List Stage := ⟨10^30,15*10^29,(List.range 10).map (powers (10^182) (10^30*0xb263cc256141bb546a87c5b19cde4e8a68d2755776daf874771e88d08b33e753fc8b5fb099a1954b027b0835798729aad5ff33c25f1b346f9155025f52ec52,1+10^30*0x13eb0867c6fe99a72205aaf3f018bb2715c633481e33c3a0e039ff9bf4762f8ad9a9259d80763d5cb9351d3f22df067865f33bbdc4f0df507217ef2705689d7))⟩ :: L30
def L28 : List Stage := ⟨10^29,15*10^28,(List.range 10).map (powers (10^182) (10^29*0x107518d0c84a02a0df2a8e12fbfeca8c26e99f8241e668ee6beb3a9c1c547b53ac025d799c270b55ef28005262579ea307397e1d233657901b9155025f52ec52,1+10^29*0xdab2e0422894741bbdba829d3b42a2f8e88222151c8f687c266b6d591935eaea321f30ea66b3d03e1f519f11bcbf1a0cb7fdfc95b07e3c6454ec00a605689d7))⟩ :: L29
def L27 : List Stage := ⟨10^28,15*10^27,(List.range 10).map (powers (10^182) (10^28*0x553ba1134b242211747f641efc1ce587212c514d2ac2ef633e6ad94e84102f717f391617d8071577484e27df5457165ea289514d8d2403afbe9155025f52ec52,1+10^28*0xaf26ab49bf822f727c342c67e1299c76feee78870db8018a1e3bf3e6b710bbf554bd15e90e382fbccaadbcf92a56d8ff2c10355d3b6c4c83290679bff85689d7))⟩ :: L28
def L26 : List Stage := ⟨10^27,15*10^26,(List.range 10).map (powers (10^182) (10^27*0x3abf69e59ec31a57ff7a855e598df46807d7e2e5104a6b10d134c1400db0bf63e8481d661a236898f1f6632b34edf2a903a938d7eaceb82d9055155025f52ec52,1+10^27*0x11c5817aad5001069f71b07e0b66c88b1057e5cadb1fa14237ecbf293fff3e91eaa1bb99c9de3b400a8cbe4d95fa27f29a027ee7b912ad336315f3f85545689d7))⟩ :: L27
def L25 : List Stage := ⟨10^26,15*10^25,(List.range 10).map (powers (10^182) (10^26*0x3e9eb4b5cfd3d9396167c49a5268fba27aa161895a81707befac7d230308a10c95a9c3e1eb1ec494aa23cac51d2aa6ac63b6730968207010eb5a8155025f52ec52,1+10^26*0x2ddd70614ab0bd83c7189df5a4f2e9de087fc89db4a138d4816cd13e7fbcdfbaee52b567c6ae89681008e1ab6272ce213139bd669d8f299800fe59b9b2aa5689d7))⟩ :: L26
def L24 : List Stage := ⟨10^25,15*10^24,(List.range 10).map (powers (10^182) (10^25*0x198fac126c5b9fc0bf38350549988304c03c230127f1b226804502ab8231f0d30cc5d12fb32a76e45ad552c1b55b110e3b62bd32261fb31644293ad55025f52ec52,1+10^25*0x25b3dc446b0946c0cd2525692450c439466e103b22330c39195deb7674ea042d410c2b9a39d84f84f8cbea2c9177c82ed7f69dc15614ee4d5b760ebf91d995689d7))⟩ :: L25
def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^182) (10^24*0x11321c7efccc42a8754baae9e71771ebcdedc4e2b456daecb10af68d986859f2ee825acd49ab9b6ea34d4de5316feda3bece71a5e772ab75e28891b055025f52ec52,1+10^24*0x408b993082876e3abf3d95ca08209f8d22a9d043a8e6fe432758314731f358d97b1911ce8f38abc0f9e694be77dfbe95f083fc98fdddb0421fe2ea1b2a84ad689d7))⟩ :: L24
def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^182) (10^23*0xb25653211d1d109c8a712af049d4370560205b2ff6b044089508c1dcc074a1a23cfdf8b11ef1d71b1b24b8ecff7aa1170a8bcd77d9ecb6a9c513824f15025f52ec52,1+10^23*0xc9f413c4f8dd4ce161ff91d62c10bf474eff439ffc084feb656c1d83f0d36ca6e38e5399d8154976c88d24fd231fb3da4172599a1352946e67c1797d8695c9689d7))⟩ :: L23
def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^182) (10^22*0x9e400619e5c96c8fee2c95bc77373a44a06804bad21037359a0a3184cb1244198e514c05e462d83796779f6aad733592e745af04c0b7c7690b04d37ea45025f52ec52,1+10^22*0x1b1b6c7b7b6c6ca07a2dc1ba276b71ab95a735f7845659c7014148013624636df49d90f5f69a4b01b098c4d2d23bc286107fba2938582fff4a1b4aceacdc977f689d7))⟩ :: L22
def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^182) (10^21*0x3a9bb76234e08a26ec75142a4032a267b21726a89c9bb90f37230ff958e172ff1f4b3c7bafe9b2ea649cd5261580a5e462ef8512b54fe1ad7609b1a2b0f1025f52ec52,1+10^21*0x43f2e2a6917195ce6785f4c92097f3b2a35341a4d2b9cc0e159b2770fbfe4b3594c69936dc989da73ee3d40d4921c7d524c1c88d8ccf8222b889d8cc5785ecade689d7))⟩ :: L21
def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^182) (10^20*0x21fb3b3c9a627906b1ebc095db6260efc9c75241bff341e7cc26357d83bfe740aeeec677df6db4c48b9d7ee264a23f0679b821ecde0cd0670eed763479954025f52ec52,1+10^20*0x1751758701c9529df47d4af6fb403609d61a062d986cf93d1ce7e9320409f5354d6b13074a4d649fabc44bbde632f9a106e807b58fa1a54d27685de19f822a3667e89d7))⟩ :: L20
def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^182) (10^19*0xa6aca9fbc88a9d6203e559e0cd5e8e9a4773d0ba9cb651517996bd2a72bc32d57393bbf38fa4f937a3afcb679dfa8ae90538182cbb4c4f263c35386560c4ac25f52ec52,1+10^19*0x10e1685119693c3c0dc8fc8b3bd186d0d0f98d3629d56b640cc339dccb291d1ce8249ed347478eca273f42b3cae8d1ba9d9ddafbfcd0a0f3e1e5f2b103e72248df5a89d7))⟩ :: L19
def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^182) (10^18*0xd80999e99fe01128a398bf795c1362f8d43e291d1497ee2e1305eb0804599b83d4feabc0a6872dff5e73e4d3fb68da9dea64473803f6c3e2800f20b753a1ebf25f52ec52,1+10^18*0xd2aa8b4ba081ce7e723f42eb9c6b491b0be445a1551ddefb0581837783398bf75b0b7d747b99fc662c6d3540423fd948d60e9ed363f8db7262be56e5130b91316b7089d7))⟩ :: L18
def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^182) (10^17*0x3c61f61ab4945322c6e6747319cd686a2185fd34ce77add1883dc851d86ff5f0b66bf021b1f37fb3fb0a644640b5553f3f12612a7539e29aefda3726cc6cef01e5f52ec52,1+10^17*0x7fc6d59e6b7ec91ec8564ff163ec59f43a72f96b0594bf20ce3d187b5ea70d223e3806e2181299e00e20faa62cfc403d3b2cd038113c223326629985e522cc8a8463f89d7))⟩ :: L17
def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^182) (10^16*0x8de8714954edb21036d27afad06f327c20b2322933a6e7249e22de7fc16f9a19c735e1ebabccf68049ccd1c2fd50715e7900f343acc3728794232782d519e14ee15f52ec52,1+10^16*0xd265f7b093f6371cd3fefe80ac91dd566ac7e2ba66f5f476f2fc073f3903d1b44681f442a431f884ce4bd54bd51e8a2a84c6a8b534e08f89db3cf0a89b5eb0bd4dc2109d7))⟩ :: L16
def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^182) (10^15*0x2a333af4fd20303474349ab801c2ddbb6f6b8e3cdb558131e9f889c1acd7aefe1360b30f9c13ec6aa116e10f6bd483093a987ea0be347f47f7d53e50a974d1c5f301f52ec52,1+10^15*0x261e842cdc04c2a39219881dfc1ade1825c07aac50055bb40ddf7046bedded58422f9573991401a3bea7c1014864c3b674590727f42e18a538f2ddad046944cfb2217eac9d7))⟩ :: L15
def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^182) (10^14*0x3ec8685de308aa576886daee57404a1c6877be71c63127c24eb8369d0a311acc28dd8aae333aacdf0ef665ec23fe66f233febc8ea69aa88602290f1a45fd3d029974f52ec52,1+10^14*0x3703143e9e49d3e13122d5fba4c73d706bdd6a4bb0e2ab59ff7181f1b157f257941156c73674c0778cd6104522da104e94ecd447a0552aae74dee2a2b834a6110093c2b229d7))⟩ :: L14
def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^182) (10^13*0x1326a2f1e8d9b4b001cb8d22d9e86537df3ddfaf16e3db8add7c1423b9e8f845e37a7ec17bf169d54c71da57c51c704a164b1f564b18ef0212dd8c81c3af23f7f3d88fb52ec52,1+10^13*0x1a17730ce797f98c27f8ee8b4dea50b13ae2a1d4cd8717ffd335ab4692e0c029e8ed6fa4b3c78d38975c6c87f4ae3998782ab53ce936ca78f660493c142b05cc3b441d9c619d7))⟩ :: L13
def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^182) (10^12*0xd65545d37b45a62eb0234e9baedb93a2b8fe2342292a8bda654501269ae825a25cff5d98ead72267b6bf8418128abe351df25fa46bc488ddb77767260124cb083056a1e52ec52,1+10^12*0xf23434d6bd28e7bedde6f4bc3e6d8926ef3f7d3ddea94d881953814b48510c8d2eaf0f803b91d2e9923b461dda35c250a2318acf7dc80e9dfe687a9f725d01c50426cc661b1d7))⟩ :: L12
def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^182) (10^11*0xf18c7cd8d4f2998afdb896221f61718059e2d5bfe47d207faa5e8e656283097bd60717572d844a5f7081cda83b852d3b5f20da8b8008f266a98e0db5b0f9b2f795ef92c512ec52,1+10^11*0x662e295e903e209a0755bb525ea890fdf4befbf44224c9d8ffef0b9e79e84a2e3b360d1f400ff69ed602fa2ff53242820ebe208f670d64aa33a8423917e6a5726b47eabf9e0dd7))⟩ :: L11
def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^182) (10^10*0x831c4661f7f3c6757eedecbfa169894be0591d497b853bbf78ecde1d6156b81a4d6fafaa8018f2ea39872a0213f86984b3f2082e3b9539a5a6b555d3cd7da0ba93a18beb242ec52,1+10^10*0x327a0fac8aaa83620142b0e12d66b9107a1950cbcca154dffe158e445d95bb28900bec7c0e4bae16e2dbd316f650c28045c81314130829a8dfc8ae140fcc4606f3996e4a248e3d7))⟩ :: L10
def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^182) (10^9*0x26ce9e0c73ad364e9f991a137eb48890f289d8d4f1e8fb7e00673b134e68eaf22352d9d1e56bc8dc6e4fd01079a646d0a14c474f6a2b3ca50347482ec53b77d298d28ed0416eec52,1+10^9*0x22cfbd461406bc643cc4f50d7416564924618744b8cd6611cf6436105dc34e7b6441baf096dbc9e6f87fb6f95c919107b2e949a409c79682990465b180d74ade4d4cfa62b03992d7))⟩ :: L9
def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^182) (10^8*0xaf9c2145388408cf5298f7c1785759677e148c8b37819f70fdc0c099307bf02741da82175d7d2e0e80c0710e367da29937a887a9929ec25a385ccd5b6da5849710be0ed6f0f1ec52,1+10^8*0x9addd387f41c86a88c71a257d8946382e6752635b784abb0e7ccae3bb9009a8d144922cf3f97ec424986ce2623f4b9cf9e0462be90260393038df90ba3568ff2cd306ed7307f2457))⟩ :: L8
def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^182) (10^7*0x14844b330a6eea6b2d451f96e6d82db2f5c50abf0adff3f7450e32e687fb40c9fba1df57f20877cb77fc0893fc535c3c48fc788fb38d5a3799a09d08bccb353734f7003e4348f0ac52,1+10^7*0x27e0822097b1a5dcf67d68799734f6363a50361c6952feda4204bdbaf6b49b018bcd251838aaaf6073cf72531fe17b87fdf8191c89a94abdf69f9925f7c4734a30a60e1963dfb94617))⟩ :: L7
def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^182) (10^6*0xf7dcadfdda5cce18396fc48825eeab4101cba5457f88dd9b793b3bd450d865be7084831ad05f9742264bed6efbefa5496f5edece6e804c941349f8bf5ecaf757a1cec9d36d2ae3dc52,1+10^6*0x447166fb414a368daf1ddfa8d059c055bc981ed7407c57206e592f3fb74b1e7987113be78a128e84ef8f024c783e7e4f5f293701c0495cb25d55c3bc27d05a6761f4485654a3f42177))⟩ :: L6
def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^182) (10^5*0xe58515a9572002e360a1fd49b6eb4f958fa98392d6bff3cc93f38d1998689802425fbcd1ee2563f40ad73c123bcf8fe3b216ca6a15a65073c2dddf9dc65c6f7fafa08038dd8f57c8852,1+10^5*0x905509b6752923f4d99f7a449e06150d3e6884461feeb2a76c1c560e61641e342e7a6cd2c7d48e304dab43731abf25229b50c0cbe8d73b8d28e1da7314fcd0221be193e5a8593186d67))⟩ :: L5
def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^182) (10^4*0x57c91d250841eb9394ca11df2a417cced1e5fa5e06cdf69b71a4db5c302d2f912b1d0c448f254b0f2a7db9ba99dcb56f8b722555f17fe494e0638436d5593d1f8ee1f93159952c2e2b52,1+10^4*0x5086827216a09b2ac4781cd2f859d6ca3e3b32a7834113ea6a2f228aedff63b80316486f1893d9e74922cd79a244c03b4dbc3e7e1da43227f4acc38e0eff93794a72785e9d0481b3107f))⟩ :: L4
def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^182) (10^3*0x37d21b5296fb248b8754cb0e4e0efc4751d9eae5604de4943b7bb46067ec5f1cd5954bf468e2f504a96cb587254717fdfd0f26da5cfafe8e5a0ce5eb1b88be2e10472cdc0358072ca3e12,1+10^3*0x55dd7266c6837cb36ced408ecee4c379c28b088c7ec62143ed7027bc583379927a6892d0558b12a8e094667e7707fce8a364731fee183022482b85f79c091ce6bf2104471e013a018b8bb))⟩ :: L3
abbrev leaf := terminal 2 91 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 5406642137352246113628142915992741026161611245372657803133519827773930673437323956168354898 7296678931323876943185928542003629486919194377313671098433240086113034663281338021915822551
abbrev tree := taskTree 2 182 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (termTree 2 91 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 5406642137352246113628142915992741026161611245372657803133519827773930673437323956168354898 7296678931323876943185928542003629486919194377313671098433240086113034663281338021915822551) L2 books

end LowTwo

namespace LowThree
def books : List (List ℕ) := [[880244317209483573047153827932095265,880244317209483573047153099811061760,880244317208682995504386073826426880],[2522334733901974061290690773956339470665429827383156601936924381851452516515372224528621790191268729004358632225,157352353046026249179612752641364877664613089664202935219480315731535724715819733632690317242544818899931627570,9394170331106012846737538593582676584775932926439279757991554585339106920284332753321530061921270939938455555],[267733854510143499292623740475301072811796037708338472318338658469810913768251892317592124800984068715702154785,267733854436496802281106681744403050796337677939509921042915264241333117694405589041755300389784707049975709810,279814301705639220793748105001576914213835070756992770585162392073831129783533705251588083512508530],[5002395701313361240472305628908561520548086225734393959937638956878705402468809114828625929081385298338749876305,192580491787766178794182153209089143448185220951822227316058839390314973258018427037242033219903770321320149125,4697085165566890339102261040333582609781857777970727392421724307930612227579947100920662530864091086245068805],[347584302333237007732572829999575699972139671756314161408859587363726289610418177633079526432097787735997191745,347584302250770820249738333538468626550748196686851986219930091911681019783341492332528777590753108657975591060,243502522094983749393032766033094629498122696792937495070008203108860716046472750345834848302661780],[1339917015036070759511271164370406450017017431844867832931287180994716713204541315445519665,1339917015036070759511270056017029183263654682287353882461205343355645811398839023026831360,1339917015034852112085280460993385695478467269099432191993013322691660595272116669702471680],[307659078435413970218390215080254323853190458506047233824212501757620013868198540660117061723149862595190621745,307659078343724590714449228883365546614449657102032979699005217253235907411543073199694130769672972713594978435,352437860926950163595178782938541483645259818684979093976297643255724644046874731006423799666049155],[6284699951508491483153343677035257000780663124300753861517764924209576387991469382824345390259088609875169642305,392206611323578314944398560331470002722049703406090697165590041780458506288458246216185671908911878925539344500,23485425827744740240002580354153908709151383245207120604091622322818502920587130986479104858470662334262018055],[387509526250273248634864196236896128713859599710886315893819169406675876651559648816667805645300477184293512785,387509526157998608683080880677431122368860175849375044876020044923583809500478976490467607970641374321594859685,316126081316294692194463443970059198929547444720923818461143454290754230309813776100670564456202405],[6369247484487845386416886686004464040458007715429454440963036480149893312731340912049480482875239573359186414225,356978472581911008889050602808031838905918559008792790716888260279635626738229441462545843429403707631548235945,18788340662205617732367302800904814734157308096738568238521792045410008227882745334078237327413482480568631305]]
def root0 : ℕ × Pair := (0,0,1)
def root1 : ℕ × Pair := (79,14472334024676221,8944394323791464)
def root2 : ℕ × Pair := (150,9969216677189303386214405760200,6161314747715278029583501626149)
def root3 : ℕ × Pair := (322,8801063578447437644962364569698707634360652047981718378070013667111,5439356428629292972296177350244602806380313370817060034433662955746)
def root4 : ℕ × Pair := (585,618193714031895056073532586929100700632223772064294846693785378138632320496195528151124350259251085346578405507826210,649861895889944281806870581945770817562873266522821303614932966358812510072427265769282187072202250806671411937176213)
def root5 : ℕ × Pair := (600,572952242346432246767718285942590237357555606380008891875277701705731473925618404421867819924194229142447517901959200,96100309964978446045087420307025606859722438323487946038808981838031799984351367205238184363410615527949660089420401)
def root6 : ℕ × Pair := (608,498482749043243757049257548495605814211061821713549190574430476593537913142404461653507749054226716930158470544441221,281301118819796980708220468785727873685059432185530027885348499714774352234554266527320615132416813854743457103608413)
def root7 : ℕ × Pair := (750,139996697461509576233211000055607912198979704988704446425834042795269603588522245550271050495783935904220352228801000,488310379786566556191516688856451447942006061924752830885523311222803138267352580566710331756138759882109079779505749)
def root8 : ℕ × Pair := (915,260960849559158401536613423078878547695333196930635547927006865247089657327556475114995900155941363699681600253262210,781284105942684707814466862116971667918414430629619423356698884656763643977817953320263068089323298385677440233004577)
def root9 : ℕ × Pair := (1228,713239274336353302973927720337458998766573105678383032781355383698089322063685500150155841019143128468402124817520211,605201169155749394632928152441571754499554268761172463412467168307953823956624866100510184314086818503096343957473218)
def root10 : ℕ × Pair := (1421,418039055605937395815257462473309743129972722828124734436295964881822527779042964086520742915044038192555801346275221,49437802017064654857937166476248474412293222165687729501380650680849371160440176171747621018763435479675266655055315)
def starts : List (ℕ × Pair) := [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10]
def L58 : List Stage := []
def L57 : List Stage := ⟨10^58,15*10^57,(List.range 10).map (powers (10^117) (10^58*0x6892d1cf1f07ce94b506da648b2df1227a79155025f52ec52,1+10^58*0x8ae25fac8ccea83ba7b23be9efe7e7b62da37557ed05689d7))⟩ :: L58
def L56 : List Stage := ⟨10^57,15*10^56,(List.range 10).map (powers (10^117) (10^57*0x760d621e0275fb4ccc9a65a167e78c9125ff9155025f52ec52,1+10^57*0x64ae6b4edcd4a5fc385829edcbf05a6a8e4937557ed05689d7))⟩ :: L57
def L55 : List Stage := ⟨10^56,15*10^55,(List.range 10).map (powers (10^117) (10^56*0x1b4abb06a31aa3fd6d0492a25c11057b2d81f9155025f52ec52,1+10^56*0x5464577f4175148777d60b77494cf4a39dfab7557ed05689d7))⟩ :: L56
def L54 : List Stage := ⟨10^55,15*10^54,(List.range 10).map (powers (10^117) (10^55*0x39b67f73ce7dda4c197601b5696d3c0c9f27bf9155025f52ec52,1+10^55*0x48e10c620b8d06f043de80afa382db6b57d2c77557ed05689d7))⟩ :: L55
def L53 : List Stage := ⟨10^54,15*10^53,(List.range 10).map (powers (10^117) (10^54*0x269c8c515b977bac6b3ef37260e26f11dda43ff9155025f52ec52,1+10^54*0xbd2dc0e208f55dfe413f8d0dd7a8733998a797d7557ed05689d7))⟩ :: L54
def L52 : List Stage := ⟨10^53,15*10^52,(List.range 10).map (powers (10^117) (10^53*0xe914ab9b5b672281a7fe5ee4284d950d2e9c47f9155025f52ec52,1+10^53*0x913775f3d233f50177b0114f36779c57f3f0855c7557ed05689d7))⟩ :: L53
def L51 : List Stage := ⟨10^52,15*10^51,(List.range 10).map (powers (10^117) (10^52*0x26e04ea2f5b06702c217d35c7b723e103d08c57f9155025f52ec52,1+10^52*0xe4ee4340d0ea4dcd94800bd81fc169ccede1e5425f557ed05689d7))⟩ :: L52
def L50 : List Stage := ⟨10^51,15*10^50,(List.range 10).map (powers (10^117) (10^51*0x8b2a7aea373907be1ad814c1c7ee7a95b8bef1f7f9155025f52ec52,1+10^51*0x8cdf3005190f29f3b45e75f992a33a29d6e201a8d3b557ed05689d7))⟩ :: L51
def L49 : List Stage := ⟨10^50,15*10^49,(List.range 10).map (powers (10^117) (10^50*0x1bb062bcdd6ed7c6b49c32ca38f85e5ee67427e77f9155025f52ec52,1+10^50*0x94f866de44a9f2f36474386150076e0740962e9ae51557ed05689d7))⟩ :: L50
def L48 : List Stage := ⟨10^49,15*10^48,(List.range 10).map (powers (10^117) (10^49*0x19782ffd96510699f2f4210a47275a48dc09897877f9155025f52ec52,1+10^49*0x111568a0b65b52900dcf06fe2e0616fa87ab4cba731a0557ed05689d7))⟩ :: L49
def L47 : List Stage := ⟨10^48,15*10^47,(List.range 10).map (powers (10^117) (10^48*0x54d1188a0b824563c61e0bb46022ed402e1f3ae977f9155025f52ec52,1+10^48*0x465daecec66726d99785d50739828679595d52f4fbec1d57ed05689d7))⟩ :: L48
def L46 : List Stage := ⟨10^47,15*10^46,(List.range 10).map (powers (10^117) (10^47*0x12e099c46eaae5e475c33760dc2ec0da89d4e6ae3977f9155025f52ec52,1+10^47*0xcdc51585cfe3bd40240c4cba504b8af2f9c207e81099ab957ed05689d7))⟩ :: L47
def L45 : List Stage := ⟨10^46,15*10^45,(List.range 10).map (powers (10^117) (10^46*0x413e0f722a395ef222bbf6b5bfb34babc1f5d94e8177f9155025f52ec52,1+10^46*0xb491df89a8b3ef32949141a6fa11077e83a87214303e2c2f57ed05689d7))⟩ :: L46
def L44 : List Stage := ⟨10^45,15*10^44,(List.range 10).map (powers (10^117) (10^45*0x5b031d9ce24eb8e8c67e262a8693b903055d24816f177f9155025f52ec52,1+10^45*0x69105f046087ba2d80f179f262656cfed7694ce45c1c36dee57ed05689d7))⟩ :: L45
def L43 : List Stage := ⟨10^44,15*10^43,(List.range 10).map (powers (10^117) (10^44*0x20daf4cd9a0a667c8fc1a27e65b8e4e6c7392072012177f9155025f52ec52,1+10^44*0x2da3a5ba4241d3170f7c9fe0dcecafd1d6d96c3d89adea5ae7d7ed05689d7))⟩ :: L44
def L42 : List Stage := ⟨10^43,15*10^42,(List.range 10).map (powers (10^117) (10^43*0x7b697ea4ec5caaeb459778303217c40768d97a530dc177f9155025f52ec52,1+10^43*0x27d429593411ae9e1d4fb0b94dd9132bcd91025425aba54a5cd97ed05689d7))⟩ :: L43
def L41 : List Stage := ⟨10^42,15*10^41,(List.range 10).map (powers (10^117) (10^42*0x404fae10e2393573e5ff1d1222dcc7b4db91cfd1d8c0177f9155025f52ec52,1+10^42*0xf10daab6a139af3a77f94eb7da090aafa620b788aa83ec5ad4af7ed05689d7))⟩ :: L42
def L40 : List Stage := ⟨10^41,15*10^40,(List.range 10).map (powers (10^117) (10^41*0xd8430df1b71463bab88d1ea9d92c276fc888efa493230177f9155025f52ec52,1+10^41*0x66481d1e95e658501eaa9e26737eeb362d27c0517dabdf37613de7ed05689d7))⟩ :: L41
def L39 : List Stage := ⟨10^40,15*10^39,(List.range 10).map (powers (10^117) (10^40*0x65f3637b61d59d0fc91ba49a3f27685cda5f26c00f8670177f9155025f52ec52,1+10^40*0x931b2e4af79d26b9f2d0c45c06f0c4ef50835eab712a388dc59a2ffed05689d7))⟩ :: L40
def L38 : List Stage := ⟨10^39,15*10^38,(List.range 10).map (powers (10^117) (10^39*0x2201f6088c1cb4f345cf9c208670ea5da2f901d9cef2bb0177f9155025f52ec52,1+10^39*0x24bdf93bc4cadf6984ccc32c468f07ad0d04078098a3be0039a5ad1bed05689d7))⟩ :: L39
def L37 : List Stage := ⟨10^38,15*10^37,(List.range 10).map (powers (10^117) (10^38*0x373ce805e4088e75191fe7cb03b21548a82b31c4a4cc4520177f9155025f52ec52,1+10^38*0x4e82909c1adc36ce1f43ab2713a914cce1f05f084ee9225f28fc6e151ed05689d7))⟩ :: L38
def L36 : List Stage := ⟨10^37,15*10^36,(List.range 10).map (powers (10^117) (10^37*0x32ad44a27e4b7fd14285a8316cc5e3bae4b9cd540762d6f4c177f9155025f52ec52,1+10^37*0x318abe3de2d552ec66b4fb4cbfcedcd5642ae6053cc73e56b79863ccf0ed05689d7))⟩ :: L37
def L35 : List Stage := ⟨10^36,15*10^35,(List.range 10).map (powers (10^117) (10^36*0x14a26bb2bccd49653e1ada865c8ea06310bbf909dc2c9c242f177f9155025f52ec52,1+10^36*0x188f7d7ccd103957a67dec2e28f8bf095f70083888eeafe16a34c737e1a6d05689d7))⟩ :: L36
def L34 : List Stage := ⟨10^35,15*10^34,(List.range 10).map (powers (10^117) (10^35*0x11f3f988a306ccb1df9b4c6da684c712cc999509b8a2c0fa1c5d77f9155025f52ec52,1+10^35*0x6511ad6312b5b81703b507ecd3456a779ee85f28c7789d4890744db76382d05689d7))⟩ :: L35
def L33 : List Stage := ⟨10^34,15*10^33,(List.range 10).map (powers (10^117) (10^34*0x238e73dd6eea6db6a7929c3d421694169eee8a2725293e303cf077f9155025f52ec52,1+10^34*0x2ba20b3264034ec8bdee9e11082c627d267803548b01cedaa405db2a8a18d05689d7))⟩ :: L34
def L32 : List Stage := ⟨10^33,15*10^32,(List.range 10).map (powers (10^117) (10^33*0x310a67594a21f73d66c1d5393a594e3e198dd4f61c2dd8fed7fd337f9155025f52ec52,1+10^33*0x4e64eec3d91f1f0ffa46bb2a0281b3577ec5d27539f5c9cf7ba8f402e94127d05689d7))⟩ :: L33
def L31 : List Stage := ⟨10^32,15*10^31,(List.range 10).map (powers (10^117) (10^32*0x8f99129404ba0a7f6fe8bba8a3a6a563ca414d5ce13c1bb3c5ca767f9155025f52ec52,1+10^32*0x2419cfd3f3ecd783a31c9dd43fb5a0649d17b1679590ff02741deb953af86a9505689d7))⟩ :: L32
def L30 : List Stage := ⟨10^31,15*10^30,(List.range 10).map (powers (10^117) (10^31*0x2e22cda5d53fa5418f060d4f66911cb601f7368444e389ae2c8b87653f9155025f52ec52,1+10^31*0x2e6b9c1f98e9bea2c707d37dc8ee987adbfe0d5c986da0025a8c4fe5d55cf403105689d7))⟩ :: L31
def L29 : List Stage := ⟨10^30,15*10^29,(List.range 10).map (powers (10^117) (10^30*0x1fa51f00a19b3bee51e927a28b660a4576a828d43895ce0b274df1b346f9155025f52ec52,1+10^30*0xb276593ec10ca3ee153169f8d41b2aef72a7c1688904686765cf0df507217ef2705689d7))⟩ :: L30
def L28 : List Stage := ⟨10^29,15*10^28,(List.range 10).map (powers (10^117) (10^29*0x90a1c805e28ae7c53567490a58e12db81e588807553623e61553657901b9155025f52ec52,1+10^29*0x255ab620efd70c5b9f9c033dd1aebea9e101811625852e14f0907e3c6454ec00a605689d7))⟩ :: L29
def L27 : List Stage := ⟨10^28,15*10^27,(List.range 10).map (powers (10^117) (10^28*0x2f7ee06e683b818be96d9bed4c3ec7e6a424246a31616d4018992403afbe9155025f52ec52,1+10^28*0x260f00295bd3c1625efe6787a501d2f4a0910ab010faee7e50076c4c83290679bff85689d7))⟩ :: L28
def L26 : List Stage := ⟨10^27,15*10^26,(List.range 10).map (powers (10^117) (10^27*0x473b9b391fc22f9078c02f3f7c3dcf99fe2695a6b97c066e39d4ceb82d9055155025f52ec52,1+10^27*0x24c99fd09447a7e4f49198b0918baeeca393785092aff83a5cd012ad336315f3f85545689d7))⟩ :: L27
def L25 : List Stage := ⟨10^26,15*10^25,(List.range 10).map (powers (10^117) (10^26*0x1a386c3d2b39026dcc25983e79da2510f3ee71baa78d81aad523c87010eb5a8155025f52ec52,1+10^26*0x2a8764fc680bc69eb783efe9fd45672d9f66a55168fa534a2a3537299800fe59b9b2aa5689d7))⟩ :: L26
def L24 : List Stage := ⟨10^25,15*10^24,(List.range 10).map (powers (10^117) (10^25*0xacb096936e85c6f2bbdea2e04eb44f4309048e920a3d9c3c472e3b31644293ad55025f52ec52,1+10^25*0x41bf5612b063c36cc9a22a7f19881fcea3ee6eb25a4f0ea4dfcd6ee4d5b760ebf91d995689d7))⟩ :: L25
def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^117) (10^24*0x119215820f3ab9abccc0fd576a97df4f1e3dd4c709602d686271758b75e28891b055025f52ec52,1+10^24*0xbb49b73f62e4df2490a63161a75714e80726a66e4227b2544f3d19b0421fe2ea1b2a84ad689d7))⟩ :: L24
def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^117) (10^23*0x130b4f099d80183e42a57f6e6acbd86b55a562390248db071b16b9bb6a9c513824f15025f52ec52,1+10^23*0xc028bd0546780deffe920c95f53c2640f4b01bb8e30affe80eafe0a946e67c1797d8695c9689d7))⟩ :: L23
def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^117) (10^22*0x31a6a677a5f093bcc1c5f78015c0336bf8b51352d812738de74ce26f690b04d37ea45025f52ec52,1+10^22*0x5f77c0918c46e200d4c87f62492f80f6a88204fa9282fc3f1d48947ff4a1b4aceacdc977f689d7))⟩ :: L22
def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^117) (10^21*0x3cfb03c9c9caad2a916e7cb184276310b97606a8e621bd5337c2d475ad7609b1a2b0f1025f52ec52,1+10^21*0x2371440a7e81a9e49952f9d7d9971d4a74f842b8a96e5db88792c72a22b889d8cc5785ecade689d7))⟩ :: L21
def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^117) (10^20*0x2ec9d231fbfbdd9bc79d09f0c672d01fbfbb0607bf8b041ce9c1a16b270eed763479954025f52ec52,1+10^20*0x1a41a512d17e2b6e8846359f0b0b87e9c4f73db8ea728787b246306b4d27685de19f822a3667e89d7))⟩ :: L20
def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^117) (10^19*0x1092d5919dc05f10826c7fc6f44e06498637a68d6ab1d5b6316a1905c663c35386560c4ac25f52ec52,1+10^19*0x151328cf7f6515c49b52161252e07c27e75d5ac9b98383c96ee058bf3be1e5f2b103e72248df5a89d7))⟩ :: L19
def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^117) (10^18*0x19ad8e12c4118781a5cc128570e02634bd83b05213622c691022a05ac2800f20b753a1ebf25f52ec52,1+10^18*0x93dbcbd8a125f062470edb4b8d0b547c52304eda673349565941abf6b262be56e5130b91316b7089d7))⟩ :: L18
def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^117) (10^17*0x118511118731dc8f2958af956deeeccf4345f76b0b6e17e0483086cf96eefda3726cc6cef01e5f52ec52,1+10^17*0x99b11bfa8f37ce791d7c1642dc520319a824c4e70305d3b4a4ffa8ae7f26629985e522cc8a8463f89d7))⟩ :: L17
def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^117) (10^16*0x76026a4b1da9fee2169cb32bb45a319e4a0a0d1b7c30e06ab3b551d841f4232782d519e14ee15f52ec52,1+10^16*0xa4aa2f728e58f8d6ecb63ce76ec2516e5f1be49bfa46e78f5d6c54e54f1db3cf0a89b5eb0bd4dc2109d7))⟩ :: L16
def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^117) (10^15*0x581f0bdc5fc1b2123b65e338a3946f0a036e634d9bad465572f046eaf3fbd53e50a974d1c5f301f52ec52,1+10^15*0x471544863b2d4aafe1671b200f26f7e96d842e31c799107aee28010ec870f2ddad046944cfb2217eac9d7))⟩ :: L15
def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^117) (10^14*0x1522d863cfad5684c8b54134f259007b8cefe7b52b3c021f4f16ea47b1e8a290f1a45fd3d029974f52ec52,1+10^14*0x6ab8032020094683de15de3ed3e388cd87043060d47b27fa84087361596dee2a2b834a6110093c2b229d7))⟩ :: L14
def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^117) (10^13*0xd270c19082e01373bc452d6ba568d242d6eb4282fb07155dbd3f39383c26d8c81c3af23f7f3d88fb52ec52,1+10^13*0xcde4e15e9a9ede52829548fc588c1269f144b5f5416e7363d259d22c12f60493c142b05cc3b441d9c619d7))⟩ :: L13
def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^117) (10^12*0x12944b6dec65ff4c3ef5a02a9f0324f492628f67951d4d9b9562a26cdd4895767260124cb083056a1e52ec52,1+10^12*0x14e704e21b9abb8edb4585c672c8343f4f0153776f1f0b49de08813114d1fc87a9f725d01c50426cc661b1d7))⟩ :: L12
def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^117) (10^11*0x75d42cb84fafafb1f75722e2194aec95284a4d613cfc888ef892976c8772e20db5b0f9b2f795ef92c512ec52,1+10^11*0x7c593a079613aab78680a366238e156ea0334842d2cd5414fe2c0150bef7bc423917e6a5726b47eabf9e0dd7))⟩ :: L11
def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^117) (10^10*0x13303fae45c2da29596f5e178d393b61e14cb82f8776bfd93fb47b0498e6e255d3cd7da0ba93a18beb242ec52,1+10^10*0x8c0d14ed2335bedf4a0c7ec3de19be8681db9c6abd93f7c83b98a43d3424302e140fcc4606f3996e4a248e3d7))⟩ :: L10
def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^117) (10^9*0x4a9dcfe1a9031dec4608ca1d2440650c6b65c898def883643a604c9be0d777882ec53b77d298d28ed0416eec52,1+10^9*0x2a12001ac37f998518668125b225a71cf72da20abe5bdf0fc9106c416f8ec8d5b180d74ade4d4cfa62b03992d7))⟩ :: L9
def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^117) (10^8*0x3382ce4aee36dde388dd94572f59110d51bca5831f50a88690ae1c65eefe39c4d5b6da5849710be0ed6f0f1ec52,1+10^8*0x22aab7e24863c1011bb763adc9ac6b1c824816a1d296e2de0d371e00eaf8399990ba3568ff2cd306ed7307f2457))⟩ :: L8
def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^117) (10^7*0x216fde1566cda5698a103413b6e7adc4f873228cfda87d64f51d0df07833bb6ac8bccb353734f7003e4348f0ac52,1+10^7*0x1d299c694bf521ae827a6f9462027b9b6fe9224326fec8dc80b7e6c7f115f375a5f7c4734a30a60e1963dfb94617))⟩ :: L7
def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^117) (10^6*0xa098da68eae897654c2440bba1cb03357df6dbdedc5cd8cc466e704b6f09f18b3f5ecaf757a1cec9d36d2ae3dc52,1+10^6*0xb3558cc30b6b9404f66b1fc422c98f24906ce0e18df600ca3054f04dc8322e5b3c27d05a6761f4485654a3f42177))⟩ :: L6
def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^117) (10^5*0x7a2c3ad6142f4984cdc2a0f6baafad2421dfff574d00003b91e4f645d1cb3e43edc65c6f7fafa08038dd8f57c8852,1+10^5*0x49b3367804444a3e459918bf18d128f7ebe28612d70e8d2d83115eca29b608f60314fcd0221be193e5a8593186d67))⟩ :: L5
def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^117) (10^4*0x4fa3ab60a1febcbc3473e4e15b42e0acae2339b8b56bf46b898a2a3ddd2ef0d61ed5593d1f8ee1f93159952c2e2b52,1+10^4*0x7e84f0b5270e4285c4c59a6fdb4bc0d5ea20fbf660408e755a8123579f9c1ef1c60eff93794a72785e9d0481b3107f))⟩ :: L4
def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^117) (10^3*0x42c8f9df75e88c787ec22f3f2725de95d3c49b877326e8bba70a4ccbae4aebc3aa5b88be2e10472cdc0358072ca3e12,1+10^3*0x51c6dea96898c442771405ccb803643929e73aaab71d40d089ce72af344f7efc725c091ce6bf2104471e013a018b8bb))⟩ :: L3
abbrev leaf := terminal 3 58 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 150000000000000000000000000000000000000000000000000000000000 100000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000 1026161611245372657803133519827773930673437323956168354898 9486919194377313671098433240086113034663281338021915822551
abbrev tree := taskTree 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (termTree 3 58 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 150000000000000000000000000000000000000000000000000000000000 100000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000 1026161611245372657803133519827773930673437323956168354898 9486919194377313671098433240086113034663281338021915822551) L2 books

end LowThree

namespace LowFour
def books : List (List ℕ) := [[967838862055572973385408705753487481542573114145,967838862055572973385408705753487480814452080640,967838862055572973385407905175944713788467445760,967838862054692729068199222180440327714641018880],[50620486829162572585862101382589379798770197363323151940146887613362799093425656021117018245446062585514882515745,3163486858999813656965325915680929898171161060660452643857603017700994885763989412196999648068976817855870796850,197277576953217725833344611283555490366435181113704886547874223458430304475825727695058923093440962421617328195,11742712913881982061662942043123300861353703011704100424367666804568199836005975969423359386844108646489522180],[81283058789876294528568221876121396354286288324175316735811521636569189760402262330108657480963351735218569508385,81283058789802647831556704817390498332270829964406488184536098242340711964328416026832820656552152373552843063410,307659078343651967155227884915192948099118486901831092791513026512981148272908089912317747017134069560897437810,307659078343372152853522245694399199994116909987617257720756033742395985880834258782534213311882481477384929280],[91579069472765049941438789548613039426682748139969422263946527353414055483527553474141721680194336325974322349345,5603622602503496722604587398190619012581601590591511496316614364173774352303592078980704799000508851077041358930,342887217085300049327252495967822789887949177543678886705458650888772796290157950332958890330295619890517639250,21136883244977314973220856659605080071473843659043307396199272372994608849959100982472967192241261493174140930],[90940265890251079940341480361366538077107627992827483777287454703435235842046349370855207824342477273221132490305,90940265890168613752858645864905431003686236517758021602098525207983190572219272685554657075501132594143110889620,267733854436460490501496092323744671132157606916471722721841631972966277832227037712023013749271519289684263060,267733854436216987979401108574351638366124512286973600025048694477896269629118176995976540998925684441381601280],[1473254338287069228145354392155836451169293796655071132447418699884893386029156845882753319802786903345,1473254338287069228145354392155836450060940419388317769697861185934423304191517774980947617510368215040,1473254338287069228145353173508410460465916775900532582284673264243955112170853789764820895157043855360,1473254338285729311130318321396325180004923390205054115015573832051962098848162129169548778487341383680],[101201048434399289440350559544889135399546239822189611796150411260196859371926146285693135896878937625306125600305,101201048434307600060846618558692246622307499020785597542025203975692475265469490818232712965925460735424529956995,387509526158034920462691470098089502033040246872413243197093677191950649249673148178482045414331055416545378435,387509526157682482601764519934494323250101705388767983378408698097974351606417423534435170683324631616879329280],[100562244851884294165476000831814504902555394460785570285850366129713889589579309133494210393194741071032015169345,6282351408925683474132878964553912933617579726470959656215568010848003482331130947763654899591913375837930392180,382812440992346278862541798775152876728467350508463711239628600035778995417726920632959348566564850478201438375,7045627748334315605883984734882411247459397364134540600314074257754506284915697147089730726251567616276561930],[101804623878172713528586380243166590999163511982899572773537434750092436792832928566421787764282745110151779362385,101804623878080438888634596927607125992818512559038061502519635625609344725681847894095587566608086007289080709285,347584302250843443808959677506641225066079366887053873127422282651935778808992095978187312146468505145332203685,347584302250527317727643382814446761622109307688124325682701358833474635354701341747877498370367834580876001280],[101924399549884955831187628875422788837785702984882744802980729362224473919000323414986807333126033168500997007745,5728095359390005790742251544279873612952276482152158399042357844300350943110539885563357175961416237463149480600,317053248674719532235318744165841226204096467559290839388494352552741046944992747505554340755912415090644615320,16439798079429648517441899351364190457579538011473747572145679826180915298868822160139338531648720462961180680]]
def root0 : ℕ × Pair := (0,0,1)
def root1 : ℕ × Pair := (79,14472334024676221,8944394323791464)
def root2 : ℕ × Pair := (113,184551825793033096366333,114059301025943970552219)
def root3 : ℕ × Pair := (117,1264937032042997393488322,781774079430987230203437)
def root4 : ℕ × Pair := (150,9969216677189303386214405760200,6161314747715278029583501626149)
def root5 : ℕ × Pair := (322,8801063578447437644962364569698707634360652047981718378070013667111,5439356428629292972296177350244602806380313370817060034433662955746)
def root6 : ℕ × Pair := (344,348548520675021628424024078524038024981674935849553053830206986267617333,215414832505658809004682396169711233230800418578767753330908886771798637)
def root7 : ℕ × Pair := (479,14847061494575945648081290145228607189038829076215134884313127297923138542545712321,98133389068150256767486070420752187588072561774116509929361729683723821683646575039)
def root8 : ℕ × Pair := (585,632223772064294846693785378138632320496195528151124350259251085346578405507826210,17562873266522821303614932966358812510072427265769282187072202250806671411937176213)
def root9 : ℕ × Pair := (600,37357555606380008891875277701705731473925618404421867819924194229142447517901959200,6859722438323487946038808981838031799984351367205238184363410615527949660089420401)
def root10 : ℕ × Pair := (608,14211061821713549190574430476593537913142404461653507749054226716930158470544441221,73685059432185530027885348499714774352234554266527320615132416813854743457103608413)
def root11 : ℕ × Pair := (705,57068777324159443678590358026859129109599109446646966713225742014317926940054191330,52746766776753741738279860246291162932098104341810018762401600714179499797853539653)
def root12 : ℕ × Pair := (750,12198979704988704446425834042795269603588522245550271050495783935904220352228801000,47942006061924752830885523311222803138267352580566710331756138759882109079779505749)
def root13 : ℕ × Pair := (795,92563804744759239172503220823069261664877091466883515638367183321660143831291627330,67330305914891352398829018164037784860890097725341978213033877853138921866971476017)
def root14 : ℕ × Pair := (842,15653078351800637872570251490507155509441011827371957348905671587089441714682258321,56003864547090946166976647263469574486682681338108571837837914871788356153090875441)
def root15 : ℕ × Pair := (915,47695333196930635547927006865247089657327556475114995900155941363699681600253262210,67918414430629619423356698884656763643977817953320263068089323298385677440233004577)
def root16 : ℕ × Pair := (990,96868586425109102723291106570618750075392710633321729992106743321640281356794177320,24878528146156587796158809302833414117781582774618471985790973615457322807493953589)
def root17 : ℕ × Pair := (1021,4835891067739816451104054196448910313767363259999214876196527034160759045008061321,5536673333924098370444049847927807857283404965545801074911886450810677209450610640)
def root18 : ℕ × Pair := (1222,57836431378302535456607039572026816018665428571946697730583021094317239872427815311,18361620648468177762111230118418685134926639258105385667929983612793035472906990146)
def root19 : ℕ × Pair := (1228,98766573105678383032781355383698089322063685500150155841019143128468402124817520211,54499554268761172463412467168307953823956624866100510184314086818503096343957473218)
def root20 : ℕ × Pair := (1260,60263296584740517991940493574852889712068198772212910603592977565118194745278274320,75521108007756900760226718781939679486100006853565220909996090221575992411145026841)
def root21 : ℕ × Pair := (1288,73596527760213985981793310058100904047064574689229401780689742451889848113850664331,43543560563697058811853228599697582897466159330892538099842089291867603917521969058)
def root22 : ℕ × Pair := (1383,95107506611815709383470310489969100524640948696238316303084546630923078803563484322,92601690078247690051204313145802687577097521030213417223970346369494458261922755241)
def root23 : ℕ × Pair := (1387,53342603293821617070964491887253565354497306571831833187333772263098768803585687333,70525899991942508252819557761512676728117888149141783357194332631758152934535963448)
def root24 : ℕ × Pair := (1421,43129972722828124734436295964881822527779042964086520742915044038192555801346275221,74412293222165687729501380650680849371160440176171747621018763435479675266655055315)
def starts : List (ℕ × Pair) := [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,root14,root15,root16,root17,root18,root19,root20,root21,root22,root23,root24]
def L41 : List Stage := []
def L40 : List Stage := ⟨10^41,15*10^40,(List.range 10).map (powers (10^83) (10^41*0x78d1c133c5ab5fda0cfb343e5025f52ec52,1+10^41*0xa92dd716e36e172c671f32e6a7ed05689d7))⟩ :: L41
def L39 : List Stage := ⟨10^40,15*10^39,(List.range 10).map (powers (10^83) (10^40*0x1e8294d81cfb16b35ef8faf7ad025f52ec52,1+10^40*0x2a6ddb68ff7bce088b1806ab0ffed05689d7))⟩ :: L40
def L38 : List Stage := ⟨10^39,15*10^38,(List.range 10).map (powers (10^83) (10^39*0x3421217c2d2e84f8c5e9dc88c05025f52ec52,1+10^39*0x3b50bdeab484329a0b334348051bed05689d7))⟩ :: L39
def L37 : List Stage := ⟨10^38,15*10^37,(List.range 10).map (powers (10^83) (10^38*0x10b5e6db1e70e0fa09cacdcbe335025f52ec52,1+10^38*0xfb85c995f2dc8357a7b60a261351ed05689d7))⟩ :: L38
def L36 : List Stage := ⟨10^37,15*10^36,(List.range 10).map (powers (10^83) (10^37*0xf0eb163dc00f1168ded5ee039055025f52ec52,1+10^37*0xe3b2084f871f09490c68eacb30f0ed05689d7))⟩ :: L37
def L35 : List Stage := ⟨10^36,15*10^35,(List.range 10).map (powers (10^83) (10^36*0x7f2949152cd0094df872eefc0f955025f52ec52,1+10^36*0x1092a3ea1e2834af05cf3ea0fafc61a6d05689d7))⟩ :: L36
def L34 : List Stage := ⟨10^35,15*10^34,(List.range 10).map (powers (10^83) (10^35*0x2afae3f8bc0db82630d0ebf8740655025f52ec52,1+10^35*0x9d7a839fbca7d50a1aa766d897576382d05689d7))⟩ :: L35
def L33 : List Stage := ⟨10^34,15*10^33,(List.range 10).map (powers (10^83) (10^34*0xda2470fdca514dfcc7419d23f34755025f52ec52,1+10^34*0x5a17ef1fcf3eb6366f907a28cb4c48a18d05689d7))⟩ :: L34
def L32 : List Stage := ⟨10^33,15*10^32,(List.range 10).map (powers (10^83) (10^33*0x7b1c3f33058f5285ea7a888d6ebd155025f52ec52,1+10^33*0xcd67cfc9e386ee140d194d72f63994127d05689d7))⟩ :: L33
def L31 : List Stage := ⟨10^32,15*10^31,(List.range 10).map (powers (10^83) (10^32*0x1a23b267709c75c574f3fc7c6c92c2955025f52ec52,1+10^32*0x86aab74afa0269d4016b270eb90a9f86a9505689d7))⟩ :: L32
def L30 : List Stage := ⟨10^31,15*10^30,(List.range 10).map (powers (10^83) (10^31*0x44e757552c97f5da58ae7fbd8b2421155025f52ec52,1+10^31*0x2ecf85eadca9eef97869de38032a45cf403105689d7))⟩ :: L31
def L29 : List Stage := ⟨10^30,15*10^29,(List.range 10).map (powers (10^83) (10^30*0xa4ac1ff0d3b89fabfb8654300b53647155025f52ec52,1+10^30*0x291e6f4f34e849dc4ec9777356ac9e017ef2705689d7))⟩ :: L30
def L28 : List Stage := ⟨10^29,15*10^28,(List.range 10).map (powers (10^83) (10^29*0x1aff2e6beaa9c802e8ad408870a5ff31155025f52ec52,1+10^29*0x8c1f3679cdc04158b94ab0accd4f1f44ec00a605689d7))⟩ :: L29
def L27 : List Stage := ⟨10^28,15*10^27,(List.range 10).map (powers (10^83) (10^28*0x4054897efd08051ec8210a4cead151609155025f52ec52,1+10^28*0x18212d4bd1cae65a9a49f9b10f078dd50679bff85689d7))⟩ :: L28
def L26 : List Stage := ⟨10^27,15*10^26,(List.range 10).map (powers (10^83) (10^27*0x1adbf4d4c68d39211480d46dbdb847c5f5155025f52ec52,1+10^27*0x3febbbab7b7ba13822859614f0580757a5f3f85545689d7))⟩ :: L27
def L25 : List Stage := ⟨10^26,15*10^25,(List.range 10).map (powers (10^83) (10^26*0x7c2f22890aa503899f1f67f0cb67a25548155025f52ec52,1+10^26*0x1b990ed6a651355fb1b36134633da7fcae59b9b2aa5689d7))⟩ :: L26
def L24 : List Stage := ⟨10^25,15*10^24,(List.range 10).map (powers (10^83) (10^25*0x11c2b42433a3a57e62317ea773ae91f5b83ad55025f52ec52,1+10^25*0x36c889a226cfa8dcdc1466a177cb1529ccebf91d995689d7))⟩ :: L25
def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^83) (10^24*0x920495758852408a09adf3786d5016bae21b055025f52ec52,1+10^24*0x4e9bfe34c8c8c4bd2add17d1a714603b3bea1b2a84ad689d7))⟩ :: L24
def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^83) (10^23*0x6e45a3cf28baec71aace489b850fb915f4424f15025f52ec52,1+10^23*0x5798c6837febf2fd3c88b71894ee5967363797d8695c9689d7))⟩ :: L23
def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^83) (10^22*0x3defd24d45dc871d420987fcbfb3671e9aed7ea45025f52ec52,1+10^22*0x7c275e6479a00707f87e31d2e7be1b30330ceacdc977f689d7))⟩ :: L22
def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^83) (10^21*0x36bf5b5f74deec8443f5a6bd58f91d160208a2b0f1025f52ec52,1+10^21*0x26d791252027d2010dd8467fa131cd5c95ccc5785ecade689d7))⟩ :: L21
def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^83) (10^20*0x1cd8e924cc5d493ad9ae9fea8da5bcd628712479954025f52ec52,1+10^20*0x211770057695eb1bf2ff4856fbdeec1ee1ce419f822a3667e89d7))⟩ :: L20
def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^83) (10^19*0x574403f365a00166495494e5159da07d32f5560c4ac25f52ec52,1+10^19*0x1202e92a74ec379ae1012e27170082698a207403e72248df5a89d7))⟩ :: L19
def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^83) (10^18*0x33e48dbf50f752ea7c3b4b2fbe0c688ee0a5153a1ebf25f52ec52,1+10^18*0x3e563de24fc82416f7fe06b47a432f53faab11130b91316b7089d7))⟩ :: L18
def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^83) (10^17*0x5d42d668b64e93ab57747725ca524ebfb3c0bf0c6cef01e5f52ec52,1+10^17*0xe6cca86eb69efc618df4df6b14933d496b27e522cc8a8463f89d7))⟩ :: L17
def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^83) (10^16*0x2f328bde4cae51af8248e453b3b46d43edabdaed19e14ee15f52ec52,1+10^16*0x5b3c40d72d3a42da31e1f09f82097898d8d0f221b5eb0bd4dc2109d7))⟩ :: L16
def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^83) (10^15*0x9e0ac12e90e7d8a06ebbda0de869a28c14d30e774d1c5f301f52ec52,1+10^15*0xd25bddeeca3c26bfcf2bf2b55cb1be5d835de4a6944cfb2217eac9d7))⟩ :: L15
def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^83) (10^14*0xaf8bf65a75e6e69307d5a7e5b209ef624650d92ffd3d029974f52ec52,1+10^14*0x1435c4daaf46b8b5157ee0753a20fff9d5ee8003d4a6110093c2b229d7))⟩ :: L14
def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^83) (10^13*0xd7550b7c95362420cb457fd6e6dd2712de89c4f8323f7f3d88fb52ec52,1+10^13*0x15e6cd96343d38bda7033e3179d7769956d074036305cc3b441d9c619d7))⟩ :: L13
def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^83) (10^12*0x7e3e44d6aab3f8c7663e9786eb51fb06ad5f17160ccb083056a1e52ec52,1+10^12*0x57ec10e13d50ab677b5fd8709ded956770c49925ad01c50426cc661b1d7))⟩ :: L12
def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^83) (10^11*0x843c12bb4dd323ccbfda5cb62e127dedf4fdf23bafb2f795ef92c512ec52,1+10^11*0x610ba4e74fc9593948ae704a58562c008b57d82c26a5726b47eabf9e0dd7))⟩ :: L11
def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^83) (10^10*0x499cf5baa05464db733f4532b38070114c58ad2d8a80ba93a18beb242ec52,1+10^10*0x1e5ae01628757b3e25f8f1a05596822573f2873a020606f3996e4a248e3d7))⟩ :: L10
def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^83) (10^9*0x314599a42a2fd19a31524194900ebd50cccef33aefffd298d28ed0416eec52,1+10^9*0x1014984050e3b42fed342fe4ce20d558c0ba983a570ade4d4cfa62b03992d7))⟩ :: L9
def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^83) (10^8*0x1fc7c56d216884e9fa0efcc07569dafb1e1d43e89b02c9710be0ed6f0f1ec52,1+10^8*0x6bfa3438d2d392ee455f7b7cbe202044fb7428d9d4c7f2cd306ed7307f2457))⟩ :: L8
def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^83) (10^7*0x13cee39707e361738f5b5f2c025f2da6f39e8e6adc45e734f7003e4348f0ac52,1+10^7*0x98f3b6291d59d44c864bfd734d6da74aefb41716c153a30a60e1963dfb94617))⟩ :: L7
def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^83) (10^6*0x969f4cc57a25d759db58554daa1bca516604a5c48765f7a1cec9d36d2ae3dc52,1+10^6*0x5ba3000a50342e7812de5ae20a4bcda3c68964b897b50761f4485654a3f42177))⟩ :: L6
def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^83) (10^5*0x6b1dd7367be49246f773aa594a6f763f7a4c5d77584cd7afa08038dd8f57c8852,1+10^5*0x1c2c3c8878c0fcd4f818fd05ad68c3eb078e8efc9503e21be193e5a8593186d67))⟩ :: L5
def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^83) (10^4*0xe64291bc6c3de3bff7575ff8c80f4b35c93dbd88b63f00ee1f93159952c2e2b52,1+10^4*0x28f23900a74984db1db89b50190b5d7773f509406bd4774a72785e9d0481b3107f))⟩ :: L4
def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^83) (10^3*0x23420800020a4a074ae27e7b16819b8d8cc766713b1321d0472cdc0358072ca3e12,1+10^3*0x30f768fde079fa8527cbd5ced9c32fb6335afe226f36193f2104471e013a018b8bb))⟩ :: L3
abbrev leaf := terminal 4 41 100000000000000000000000000000000000000000000000000000000000000000000000 1500000000000000000000000000000000000000000 1000000000000000000000000000000000000000000 100000000000000000000000000000000000000000 57803133519827773930673437323956168354898 71098433240086113034663281338021915822551
abbrev tree := taskTree 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 (termTree 4 41 100000000000000000000000000000000000000000000000000000000000000000000000 1500000000000000000000000000000000000000000 1000000000000000000000000000000000000000000 100000000000000000000000000000000000000000 57803133519827773930673437323956168354898 71098433240086113034663281338021915822551) L2 books

end LowFour

namespace LowFive
def books : List (List ℕ) := [[1064150082643594561339343051470058437419713320177790521525025,1064150082643594561339343051470058437419713320177062400491520,1064150082643594561339343051470058436619135777410036415856640,1064150082643594561339342171225741227936140273023962589429760,1064150082642626722477287478496673028713959832696247948410880],[974105007058138067448355911589812377638247218246278364543131087543362712629332635991070052768396997969209102517025,60881269373310782085871189053632367263138474865845153431544115505105042771652216225800953839982705259587427128370,3804638984097653252639961057405520325676892293937748685778281244330078802220220563274177183355589355194839729475,237202800860409202487076469925746103068257272563206837876268094647783950803751407171292100532648888541680500820,14091255496657951276588345492663925137931473096968921090743764408780919455990717106526020277974820396518604805],[81283058811143480138314642569776348194376837248200486609163418398250297536241619166495925462366785842435573900065,81283058789885626655928160332271380211839897923380777087819123506449136998710964818484252994394725329800685193010,307659078426630791526683399796074827668186445876119996074538290621406182655456881563750084859707025808739567410,307659078343688278934838540386593663498159769389011872371309047740588524247909856043993467226239877430906978435,316126081316294692194463504042859401394614650553013998192538367075597261459253914357395953522049155],[1465983765594569630478521613130009268932796327179202254870088435526270033559062824274821640584078765397738489742625,90376615670384778977174235558266529732074100979410459228784002686253531512057423299929834776426227601541720741970,5641199283827880190237855505972567209856230389344863119984669298859531705640875518375518893948347012223854446930,352281387416286446899978576271587094344165187686061048440933557560007562811169110653879923464149330987113775250,14091255496649407328444665737672129499031242597867913632260002139375720597604823936593259148439459219999031305],[90940265913889792148433881734022375327080131232766465844394522125954093289196277279898980669060533024124961252385,90940265890259863119033187143625346406817476886770774870986279946714881138275678436071554718610654088682650244930,267733854527709856676037371043660074263397975929224991609596370704656843888632788228920656858793013829223618370,267733854436569425840328058737946817179099453871851393446649656547918678165392299499044124704365757298372509810,352437860926950163595178812974941584877793421600962070022408536274122503067583705440072856990908530],[1619860275618069246610498521251654782283985360909704758219595778802610308219085050695197705371931929100407747999025,1619860275618069246610498521251654782283985360908596404842329025439860750705134580613360066301030123398115329310720,1619860275618069246610498521251654781065337934919001381198841240252447562783444112421339402315813996675762004951040,1619860275618069246610497181334639746213225849638540387813145761785178463351252119408016710655218724559092302479360,1619860275616595992272211452023509427891829524458535464422940707670162889519200157309168548526049175780604961095680],[101201048457888651298904334963673830452622020599076107733192474644348082410136011314056615848620048816134991406385,101201048434398740491682327870997959871702479116927442537841645901774181251108272212919092005406545617593475049555,387509526249175351298400782403802751428020343014258239013535603273656634888454542864861084895415937585490470995,387509526157925985123859503683887355986098399917033572472285528389359075789759839078352912269847390133441003685,243502522094983749393032735996694528265589093876830291384724183342415543917741586522758516561674405],[1610242993741619765845443619324602829477291420915646574078513237162699234055617309500464114243788052478939387032625,100637398214534150454130846172541682433594588791790695933305376655563639570938969991144943719314718354970326902595,6244774727600755329805451520081521523368790776390760813690346082568047780324505557053814902909128441714316413555,232505715694929887616446999224161884067443818712593706897852703189856866368900993797824513901098480962960883875,14091255496662223250660175656815361819901998425309934364253329876357021241533072113970270336261243932929687555],[101804623901810295799536779454388839436338906318848208434983553920732716138016222800192611411896724910217175328065,101804623878163381401226441787016607141609902383694112421529825368094073673683226511106152089156650484076392786260,347584302333785956400804536916122373857469191543104792137612025136664726810370712988751834695032981932644280660,347584302250807132029349022035240509667038084399873093547626137196689229707242282533403569747973270000906535060,279814301705639220793748044928776711748767864924778363214594352540940785526071377605435420030533780],[1630804484053655946978304578502666444970752249526050125774597439363198535054856142242950912726313577657175523367025,91663617005736746331178541204379801373417425482360743311583495076412566950612997405996469173536349419341764143495,5086943234292166195067616402555283185446545248874862357121679208450808576234594670371054151217001788583796803975,277128024767528055581586885523650613502274376109788888060100444825846467344494112937230568555119363301635522695,14091255496653679302516495901823566181001767926208926905769567606951822383147178944037509206725882756410114055]]
def root0 : ℕ × Pair := (0,0,1)
def root1 : ℕ × Pair := (79,14472334024676221,8944394323791464)
def root2 : ℕ × Pair := (113,184551825793033096366333,114059301025943970552219)
def root3 : ℕ × Pair := (117,1264937032042997393488322,781774079430987230203437)
def root4 : ℕ × Pair := (124,36726740705505779255899443,22698374052006863956975682)
def root5 : ℕ × Pair := (150,9969216677189303386214405760200,6161314747715278029583501626149)
def root6 : ℕ × Pair := (285,2448823780908130212788963731840407743629812913410,6841731898333719576864360661213863366454327287613)
def root7 : ℕ × Pair := (287,1739379460149980002442288124894678853713953114433,9290555679241849789653324393054271110084140201023)
def root8 : ℕ × Pair := (322,4962364569698707634360652047981718378070013667111,2296177350244602806380313370817060034433662955746)
def root9 : ℕ × Pair := (328,2880158208040021697730983590298819190379481318411,1179803308812675106786783237939047196728424115618)
def root10 : ℕ × Pair := (330,6940119724892718502248750418536685577487386752440,4059961516852696804517766828237866387107905434029)
def root11 : ℕ × Pair := (344,4078524038024981674935849553053830206986267617333,2396169711233230800418578767753330908886771798637)
def root12 : ℕ × Pair := (379,1672639105248126232175323349533708710427892956421,2908519933430818636409166351397897095281987215864)
def root13 : ℕ × Pair := (420,9023407208374441801919604845563638678145849451440,8577397657624573049761120640548215334513341070281)
def root14 : ℕ × Pair := (479,7189038829076215134884313127297923138542545712321,7588072561774116509929361729683723821683646575039)
def root15 : ℕ × Pair := (537,7198414070984881727501992372613765176393353441442,8300776515962523401661021345087983971670690839477)
def root16 : ℕ × Pair := (585,2320496195528151124350259251085346578405507826210,2510072427265769282187072202250806671411937176213)
def root17 : ℕ × Pair := (600,1473925618404421867819924194229142447517901959200,1799984351367205238184363410615527949660089420401)
def root18 : ℕ × Pair := (608,7913142404461653507749054226716930158470544441221,4352234554266527320615132416813854743457103608413)
def root19 : ℕ × Pair := (659,6973574870375672987279950484314711352996717126441,6900035103434919224134398488960677011059078388679)
def root20 : ℕ × Pair := (705,9109599109446646966713225742014317926940054191330,2932098104341810018762401600714179499797853539653)
def root21 : ℕ × Pair := (750,9603588522245550271050495783935904220352228801000,3138267352580566710331756138759882109079779505749)
def root22 : ℕ × Pair := (782,2845091598773454671712019141462308083298359576441,5360795469329933357425781763313439968842702709481)
def root23 : ℕ × Pair := (795,1664877091466883515638367183321660143831291627330,4860890097725341978213033877853138921866971476017)
def root24 : ℕ × Pair := (841,4486682681338108571837837914871788356153090875441,1022758330489263385511067756715301085561591382880)
def root25 : ℕ × Pair := (842,5509441011827371957348905671587089441714682258321,4486682681338108571837837914871788356153090875441)
def root26 : ℕ × Pair := (876,8442729902757341091825700790758348602488149084432,2595242473813640691701043259805745267891689561625)
def root27 : ℕ × Pair := (915,9657327556475114995900155941363699681600253262210,3643977817953320263068089323298385677440233004577)
def root28 : ℕ × Pair := (963,4275603514186261573277563557017756457031808637442,2202833991516361313407194047833564766337836766081)
def root29 : ℕ × Pair := (990,75392710633321729992106743321640281356794177320,4117781582774618471985790973615457322807493953589)
def root30 : ℕ × Pair := (1021,313767363259999214876196527034160759045008061321,7857283404965545801074911886450810677209450610640)
def root31 : ℕ × Pair := (1050,9984978877398486541422811217041686547085400321400,9373657331212851990485445068045097568158383145549)
def root32 : ℕ × Pair := (1106,9720773903071109401076293015845385111988923542433,989889762335435610105134025372655189000626651105)
def root33 : ℕ × Pair := (1121,8236597355800701026432962116714770823449793555421,2860521273835959666174267231175924566479608350715)
def root34 : ℕ × Pair := (1162,7870064144198712535404096843488949156082121349431,8951233784907640314179868106583934968628863665186)
def root35 : ℕ × Pair := (1200,5626073248224067794253809132219056382939163918400,5009295781778073579513653790357382166526579640801)
def root36 : ℕ × Pair := (1208,6481701856957850174416240092952942516989745682421,3268383375820380213007491051246152206567977616813)
def root37 : ℕ × Pair := (1213,8195531734764702460367375999854301168757853543433,2213659412250391511103673618503169204652661262544)
def root38 : ℕ × Pair := (1215,8604722881779796431838425618211771542168368349410,409191147015093971471049618357470373410514805977)
def root39 : ℕ × Pair := (1222,6018665428571946697730583021094317239872427815311,5134926639258105385667929983612793035472906990146)
def root40 : ℕ × Pair := (1228,9322063685500150155841019143128468402124817520211,3823956624866100510184314086818503096343957473218)
def root41 : ℕ × Pair := (1260,9712068198772212910603592977565118194745278274320,9486100006853565220909996090221575992411145026841)
def root42 : ℕ × Pair := (1288,4047064574689229401780689742451889848113850664331,2897466159330892538099842089291867603917521969058)
def root43 : ℕ × Pair := (1374,6603855792406251543250216297313426926030540507432,1097428599010364806986505535129189474915406928693)
def root44 : ℕ × Pair := (1383,524640948696238316303084546630923078803563484322,7577097521030213417223970346369494458261922755241)
def root45 : ℕ × Pair := (1387,5354497306571831833187333772263098768803585687333,6728117888149141783357194332631758152934535963448)
def root46 : ℕ × Pair := (1421,2527779042964086520742915044038192555801346275221,9371160440176171747621018763435479675266655055315)
def starts : List (ℕ × Pair) := [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,root14,root15,root16,root17,root18,root19,root20,root21,root22,root23,root24,root25,root26,root27,root28,root29,root30,root31,root32,root33,root34,root35,root36,root37,root38,root39,root40,root41,root42,root43,root44,root45,root46]
def L24 : List Stage := []
def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^49) (10^24*0x3405a3be7adb8e552ec52,1+10^24*0x49402b29b2a19c4d689d7))⟩ :: L24
def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^49) (10^23*0x3d276dd673b6b2eb52ec52,1+10^23*0xafd230a1dde4b649689d7))⟩ :: L23
def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^49) (10^22*0x2802e31dfec10772752ec52,1+10^22*0x298467f940888b18ff689d7))⟩ :: L22
def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^49) (10^21*0x191e71da3e9f92217f52ec52,1+10^21*0x14f1d0c2ba62ce440de689d7))⟩ :: L21
def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^49) (10^20*0x59be0e96bae996e39f52ec52,1+10^20*0x342ee9bdec886430267e89d7))⟩ :: L20
def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^49) (10^19*0xa72ae8c0a267a55389f52ec52,1+10^19*0x3454054bfb7d89327df5a89d7))⟩ :: L19
def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^49) (10^18*0x7c0b400f5ca096b274df52ec52,1+10^18*0x42f040bf7428c00efc6b7089d7))⟩ :: L18
def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^49) (10^17*0xfa42fe2f7f6127fd9b5f52ec52,1+10^17*0x3e02ba3c88d707e1062463f89d7))⟩ :: L17
def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^49) (10^16*0xfa42fe2f7f6127fd9b5f52ec52,1+10^16*0x242f9a81057582d81644dc2109d7))⟩ :: L16
def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^49) (10^15*0x1e9d327dba61833e28d381f52ec52,1+10^15*0xf953f3a2b08bacb7055617eac9d7))⟩ :: L15
def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^49) (10^14*0x554ecec9cf1c2c100d2ef4f52ec52,1+10^14*0xa9f9ec17595c8e052fffbc2b229d7))⟩ :: L14
def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^49) (10^13*0x92445764e46eb07ed41968fb52ec52,1+10^13*0x701f2c41aa54ba4d2ce8f1d9c619d7))⟩ :: L13
def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^49) (10^12*0x634d98528bb740edb527c8a1e52ec52,1+10^12*0x3585388f6b9a338bcb9f18cc661b1d7))⟩ :: L12
def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^49) (10^11*0x266e8d4d17bfa07f117a7052c512ec52,1+10^11*0xe74079cfd6bcf46a9350a2abf9e0dd7))⟩ :: L11
def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^49) (10^10*0x26ddfe10429379457fd3dbcbeb242ec52,1+10^10*0x19d31224d835b03c13f5701e4a248e3d7))⟩ :: L10
def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^49) (10^9*0xe349def691ce09feb1f1c0d0416eec52,1+10^9*0x18035ee37749412d20f4bb3862b03992d7))⟩ :: L9
def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^49) (10^8*0x3c905f68ea3a539d604d76ead6f0f1ec52,1+10^8*0xb71b5af4dab3491260ea1334d7307f2457))⟩ :: L8
def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^49) (10^7*0xa8530e95b5335908c02f5fc7e4348f0ac52,1+10^7*0x77d6bcdb58c2f0127394b3b2163dfb94617))⟩ :: L7
def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^49) (10^6*0x1841b336dd49a57b471dfface36d2ae3dc52,1+10^6*0x3323a9acb1a066348166394b6654a3f42177))⟩ :: L6
def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^49) (10^5*0x9927f2ad57776fbac1901a0f4dd8f57c8852,1+10^5*0x92a194ef2a42bd30c0f3391daa8593186d67))⟩ :: L5
def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^49) (10^4*0x14fcb6d2ff04bc760e32a5b33239952c2e2b52,1+10^4*0x2ad9b7228fba4d2ee109f65964bd0481b3107f))⟩ :: L4
def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^49) (10^3*0x4503ed6e978a9b8146bf41d769b58072ca3e12,1+10^3*0x657297c5dac8c4645edf4615e8a013a018b8bb))⟩ :: L3
abbrev leaf := terminal 5 24 10000000000000000000000000000000000000 15000000000000000000000000 10000000000000000000000000 1000000000000000000000000 930673437323956168354898 34663281338021915822551
abbrev tree := taskTree 5 49 10000000000000000000000000000000000000 (termTree 5 24 10000000000000000000000000000000000000 15000000000000000000000000 10000000000000000000000000 1000000000000000000000000 930673437323956168354898 34663281338021915822551) L2 books

end LowFive
