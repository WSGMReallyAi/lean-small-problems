module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Two equal-cost constraints under calibration

Pleiss et al., On Fairness and Calibration (2017), Definitions 1 and 3,
equation (2), Theorem 1 and supplement S5.1. See notes/calibration.md for scope.
-/

@[expose] public section
noncomputable section
namespace Calibration

structure Base where
  m : ℝ
  lo : 0 < m
  hi : m < 1

/-- Finite score bins. n and p are the conditional laws given label 0 and 1.
Group equal scores into one bin before applying the calibration test. -/
structure Law (b : Base) where
  size : ℕ
  s : Fin size → ℝ
  n : Fin size → ℝ
  p : Fin size → ℝ
  score : ∀ i, 0 ≤ s i ∧ s i ≤ 1
  neg : ∀ i, 0 ≤ n i
  pos : ∀ i, 0 ≤ p i
  ns : ∑ i, n i = 1
  ps : ∑ i, p i = 1

variable {b c : Base}

def Law.x (L : Law b) := ∑ i, L.n i * L.s i
def Law.y (L : Law b) := ∑ i, L.p i * (1 - L.s i)
def Law.Perfect (L : Law b) := L.x = 0 ∧ L.y = 0

/-- Positive mass equals score times total mass, also valid for empty bins. -/
def Law.Cal (L : Law b) := ∀ i, b.m * L.p i =
  L.s i * ((1 - b.m) * L.n i + b.m * L.p i)

theorem Law.balance {L : Law b} (h : L.Cal) :
    (1 - b.m) * L.x = b.m * L.y := by
  unfold x y
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination -h i

structure Cost where
  a : ℝ
  d : ℝ
  ha : 0 ≤ a
  hd : 0 ≤ d
  active : 0 < a + d

def Cost.eval (u : Cost) (L : Law b) := u.a * L.x + u.d * L.y
def Cost.k (u : Cost) (b : Base) := u.a * b.m + u.d * (1 - b.m)

theorem Cost.k_pos (u : Cost) (b : Base) : 0 < u.k b := by
  have hm := b.lo
  have hn := sub_pos.mpr b.hi
  have ha := u.ha
  have hd := u.hd
  unfold k
  rcases lt_or_eq_of_le ha with h | h
  · positivity
  · have : 0 < u.d := by linarith [u.active]
    positivity

def Law.t (L : Law b) := L.x + L.y

theorem Law.rates {L : Law b} (h : L.Cal) :
    L.x = b.m * L.t ∧ L.y = (1 - b.m) * L.t := by
  unfold t
  constructor <;> linarith [Law.balance h]

theorem Cost.factor (u : Cost) {L : Law b} (h : L.Cal) :
    u.eval L = u.k b * L.t := by
  unfold eval k
  rw [(Law.rates h).1, (Law.rates h).2]
  ring

theorem Law.perfect_of_zero {L : Law b} (h : L.Cal) (z : L.t = 0) : L.Perfect := by
  simpa [Perfect, z] using Law.rates h

/-- A policy supplies one cost for each group. -/
abbrev Policy := Cost × Cost

def Equal (u : Policy) (L : Law b) (R : Law c) := u.1.eval L = u.2.eval R

def det (b c : Base) (u v : Policy) :=
  u.1.k b * v.2.k c - u.2.k c * v.1.k b

variable {L : Law b} {R : Law c} {u v : Policy}

theorem reduce (h : L.Cal) (g : R.Cal) (w : Policy) :
    Equal w L R ↔ w.1.k b * L.t = w.2.k c * R.t := by
  rw [Equal, Cost.factor _ h, Cost.factor _ g]

theorem corrected (h : L.Cal) (g : R.Cal) (hu : Equal u L R) (hv : Equal v L R)
    (hd : det b c u v ≠ 0) : L.Perfect ∧ R.Perfect := by
  have e := (reduce h g u).mp hu
  have f := (reduce h g v).mp hv
  have z : det b c u v * L.t = 0 := by
    unfold det
    linear_combination v.2.k c * e - u.2.k c * f
  have l := (mul_eq_zero.mp z).resolve_left hd
  rw [l, mul_zero] at e
  exact ⟨Law.perfect_of_zero h l, Law.perfect_of_zero g
    ((mul_eq_zero.mp e.symm).resolve_left (u.2.k_pos c).ne')⟩

theorem equivalent_of_singular (h : L.Cal) (g : R.Cal) (hd : det b c u v = 0) :
    Equal u L R ↔ Equal v L R := by
  rw [reduce h g, reduce h g]
  unfold det at hd
  constructor
  · intro e
    apply mul_left_cancel₀ (u.1.k_pos b).ne'
    linear_combination v.1.k b * e - R.t * hd
  · intro e
    apply mul_left_cancel₀ (v.1.k_pos b).ne'
    linear_combination u.1.k b * e + R.t * hd

/-- The reading where inequivalence must already hold among calibrated pairs. -/
theorem narrow (h : L.Cal) (g : R.Cal) (hu : Equal u L R) (hv : Equal v L R)
    (diff : ∃ A : Law b, ∃ B : Law c, A.Cal ∧ B.Cal ∧ ¬ (Equal u A B ↔ Equal v A B)) :
    L.Perfect ∧ R.Perfect := by
  obtain ⟨A, B, ha, hb, ne⟩ := diff
  exact corrected h g hu hv fun z => ne (equivalent_of_singular ha hb z)

/-- With probability r report the base rate, otherwise report the label.
This constructs a joint law, not a procedure that recovers unavailable labels. -/
def mix (b : Base) (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) : Law b where
  size := 3
  s i := if i = 0 then b.m else if i = 1 then 0 else 1
  n i := if i = 0 then r else if i = 1 then 1 - r else 0
  p i := if i = 0 then r else if i = 1 then 0 else 1 - r
  score := by intro i; split_ifs <;> simp [b.lo.le, b.hi.le]
  neg := by intro i; split_ifs <;> linarith
  pos := by intro i; split_ifs <;> linarith
  ns := by simp [Fin.sum_univ_succ]
  ps := by simp [Fin.sum_univ_succ]

variable {r : ℝ} {lo : 0 ≤ r} {hi : r ≤ 1}

theorem mix_cal : (mix b r lo hi).Cal := by
  intro i
  change Fin 3 at i
  change b.m * (if i = 0 then r else if i = 1 then 0 else 1 - r) =
    (if i = 0 then b.m else if i = 1 then 0 else 1) *
      ((1 - b.m) * (if i = 0 then r else if i = 1 then 1 - r else 0) +
      b.m * (if i = 0 then r else if i = 1 then 0 else 1 - r))
  split_ifs <;> ring

theorem mix_t : (mix b r lo hi).t = r := by
  change (∑ i : Fin 3, (mix b r lo hi).n i * (mix b r lo hi).s i) +
    (∑ i : Fin 3, (mix b r lo hi).p i * (1 - (mix b r lo hi).s i)) = r
  simp [Fin.sum_univ_succ, mix]
  ring

/-- Exact criterion over all finite weighted laws at fixed nondegenerate base rates. -/
theorem criterion (b c : Base) (u v : Policy) :
    (∀ A : Law b, ∀ B : Law c, A.Cal → B.Cal → Equal u A B → Equal v A B →
      A.Perfect ∧ B.Perfect) ↔ det b c u v ≠ 0 := by
  refine ⟨?_, fun hd _ _ h g hu hv => corrected h g hu hv hd⟩
  intro all hd
  have hp := u.1.k_pos b
  have hq := u.2.k_pos c
  let d := u.1.k b + u.2.k c
  have dp : 0 < d := add_pos hp hq
  have rp := div_pos hq dp
  have sp := div_pos hp dp
  have rh : u.2.k c / d ≤ 1 := (div_le_one dp).mpr (le_add_of_nonneg_left hp.le)
  have sh : u.1.k b / d ≤ 1 := (div_le_one dp).mpr (le_add_of_nonneg_right hq.le)
  let A := mix b _ rp.le rh
  let B := mix c _ sp.le sh
  have ha : A.Cal := mix_cal
  have hb : B.Cal := mix_cal
  have hu : Equal u A B := by
    rw [reduce ha hb, show A.t = _ from mix_t, show B.t = _ from mix_t]
    ring
  obtain ⟨⟨hx, hy⟩, _⟩ := all A B ha hb hu ((equivalent_of_singular ha hb hd).mp hu)
  have z : A.t = 0 := by rw [Law.t, hx, hy, add_zero]
  exact rp.ne' ((show A.t = u.2.k c / d from mix_t).symm.trans z)

/-- One score for the entire population, independent of label. -/
def constant (b : Base) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : Law b where
  size := 1
  s _ := q
  n _ := 1
  p _ := 1
  score _ := ⟨hq, hq'⟩
  neg _ := zero_le_one
  pos _ := zero_le_one
  ns := by simp
  ps := by simp

theorem constant_x : (constant b r lo hi).x = r := by
  change (∑ _ : Fin 1, (1 : ℝ) * r) = r
  simp

theorem constant_y : (constant b r lo hi).y = 1 - r := by
  change (∑ _ : Fin 1, (1 : ℝ) * (1 - r)) = 1 - r
  simp

theorem constant_cal (b : Base) : (constant b _ b.lo.le b.hi.le).Cal := by
  intro i
  change b.m * 1 = b.m * ((1 - b.m) * 1 + b.m * 1)
  ring

def first : Base := ⟨1/3, by norm_num, by norm_num⟩
def second : Base := ⟨2/3, by norm_num, by norm_num⟩
def plain : Cost := ⟨1, 1, by norm_num, by norm_num, by norm_num⟩

def tilted (b : Base) : Cost :=
  ⟨2 - b.m, 1 - b.m, by linarith [b.hi], by linarith [b.hi], by linarith [b.hi]⟩

def U : Policy := (plain, plain)
def V : Policy := (tilted first, tilted second)

/-- On the unrestricted domain the half-score pair separates the constraints.
The calibrated witnesses correspond to groups with one and two positives out of three. -/
theorem wide_counterexample :
    first.m ≠ second.m ∧
    (∃ A : Law first, ∃ B : Law second, Equal U A B ∧ ¬ Equal V A B) ∧
    (∃ A : Law first, ∃ B : Law second,
      A.Cal ∧ B.Cal ∧ Equal U A B ∧ Equal V A B ∧ ¬ A.Perfect ∧ ¬ B.Perfect) := by
  refine ⟨by norm_num [first, second], ?_, ?_⟩
  · refine ⟨constant first (1/2) (by norm_num) (by norm_num),
      constant second (1/2) (by norm_num) (by norm_num), ?_⟩
    norm_num [Equal, U, V, Cost.eval, constant_x, constant_y, plain, tilted, first, second]
  · refine ⟨constant first _ first.lo.le first.hi.le,
      constant second _ second.lo.le second.hi.le, constant_cal _, constant_cal _, ?_⟩
    norm_num [Law.Perfect, Equal, U, V, Cost.eval, constant_x, constant_y, plain, tilted,
      first, second]

/-- Perfection means a correct score on every atom of positive mass. -/
theorem Law.perfect_iff (A : Law b) : A.Perfect ↔
    (∀ i, A.n i ≠ 0 → A.s i = 0) ∧ (∀ i, A.p i ≠ 0 → A.s i = 1) := by
  unfold Perfect x y
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (A.neg i) (A.score i).1),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (A.pos i) (sub_nonneg.mpr (A.score i).2))]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨x, y⟩
    exact ⟨fun i h => (x i).resolve_left h, fun i h => ((y i).resolve_left h).symm⟩
  · rintro ⟨x, y⟩
    exact ⟨fun i => or_iff_not_imp_left.mpr (x i),
      fun i => or_iff_not_imp_left.mpr fun h => (y i h).symm⟩

theorem unique_constant (h : (constant b r lo hi).Cal) : r = b.m := by
  have e := h (show Fin 1 from 0)
  change b.m * 1 = r * ((1 - b.m) * 1 + b.m * 1) at e
  linarith

/-- Any admissible shift by a multiple of the calibration equation is invisible. -/
theorem shift {a d : Cost} (h : L.Cal) (z : ℝ)
    (ha : d.a = a.a + z * (1 - b.m)) (hd : d.d = a.d - z * b.m) :
    d.eval L = a.eval L := by
  unfold Cost.eval
  rw [ha, hd]
  linear_combination z * Law.balance h

/-- With group-independent coefficients, different base rates and nonproportional
costs suffice. -/
theorem common_weights (b c : Base) (a d : Cost) :
    det b c (a, a) (d, d) = (b.m - c.m) * (a.a * d.d - a.d * d.a) := by
  simp only [det, Cost.k]
  ring

end Calibration
