module

public import LeanSmallProblems.TopKVoting.SparseStages
public import LeanSmallProblems.TopKVoting.PrefixLayers

/-! # Testing a putative supporting price on both sides of balance -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePerturb
open SparseStages PrefixLayers SparseSlope

variable {A V : Type} [Fintype A] [Fintype V] {c ε r : ℝ} (G : System A V c ε)

def w (i : V) := 3 * G.w i
def p (s : A) := 3 * G.p s
open scoped Classical in
def t (a : A) := ∑ i, w G i * (if G.active i a then 1 else 0)
def reward := ∑ s, p G s * t G s

lemma weights : ∑ i, w G i = 3 := by simp only [w,← mul_sum,G.w1,mul_one]
lemma widths : ∑ s, p G s = 3 := by simp only [p,← mul_sum,G.p1,mul_one]

open scoped Classical in
lemma fit (a : A) :
    t G a + (∑ s, p G s * (if G.charge a s then 1 else 0)) ≤ 3 := by
  simp only [t,w,p,mul_assoc,← mul_sum,← mul_add]
  linarith only [G.budget a]

open scoped Classical in
lemma earn : 9 * (1 - c) ≤ reward G := by
  have he : reward G =
      9 * ∑ i, G.w i * ∑ s, G.p s * (if G.active i s then 1 else 0) := by
    simp only [reward,p,t,w,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (G.reward i) (G.w0 i)
  rw [← sum_mul,G.w1,one_mul] at hh
  rw [he]
  linarith only [hh]

variable {q : A → ℝ}

/-- Remove some width, but keep every original ballot. -/
def trim (hq : ∀ a, 0 ≤ q a ∧ q a ≤ p G a) : Schedule A V where
  w := w G
  p s := p G s - q s
  H s := 2 * (p G s - q s)
  act := G.active
  due := G.charge
  rank := G.rank
  last := G.last
  w0 i := mul_nonneg (by norm_num) (G.w0 i)
  p0 s := sub_nonneg.mpr (hq s).2
  low s := by linarith only [(hq s).2]
  high _ := Or.inl le_rfl
  room := by
    rw [← mul_sum,sum_sub_distrib,widths,weights]
    linarith only [sum_nonneg (s := univ) fun a _ => (hq a).1]
  early := G.early
  after := G.after
  fit a := by
    rw [weights]
    refine le_trans (add_le_add le_rfl ?_) (fit G a)
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
      (sub_le_self _ (hq s).1) (by split <;> norm_num)

theorem trim_bound (hr : price (15 / 4) (5 / 2) r) (hq : ∀ a, 0 ≤ q a ∧ q a ≤ p G a)
    {z : ℝ} (ht : ∀ a, 0 < q a → t G a ≤ 1 + z) :
    (r - 1 - z) * (∑ a, q a) ≤ 21/4 - 9 * (1 - c) := by
  have he := (trim G hq).restrict hr
  have ht' : (∑ a, q a * t G a) ≤ (∑ a, q a) * (1 + z) := by
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    rcases (hq a).1.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (ht a h) h.le
  have he' : (trim G hq).R = reward G - ∑ a, q a * t G a := by
    change (∑ a, (p G a - q a) * t G a) = _
    simp only [reward,sub_mul,sum_sub_distrib]
  have hb : (trim G hq).b = 3 - ∑ a, q a := by
    change (∑ a, (p G a - q a)) = _
    rw [sum_sub_distrib,widths]
  rw [he',hb,show (trim G hq).W = 3 from weights G] at he
  linarith only [he,ht',earn G]

open scoped Classical in
structure Extra (G : System A V c ε) where
  z : ℝ
  z0 : 0 ≤ z
  act : V → Prop
  due : A → Prop
  after : ∀ i s, act i → G.active i s → due s
  fit : (∑ i, w G i * (if act i then 1 else 0)) + (z +
    ∑ s, p G s * (if due s then 1 else 0)) ≤ 3

variable (F : Extra G)

/-- Add one first name. When active, its row needs no inversion payment. -/
def grow : Schedule (Option A) V where
  w := w G
  p s := s.elim F.z (p G)
  H s := s.elim F.z (fun a => 2 * p G a)
  act i s := s.elim (F.act i) (G.active i)
  due a s := a.elim (s.elim True F.due) (fun a => s.elim False (G.charge a))
  rank s := s.elim 0 (fun a => G.rank a + 1)
  last := G.last + 1
  w0 i := mul_nonneg (by norm_num) (G.w0 i)
  p0 s := by
    cases s with
    | none => exact F.z0
    | some a => exact mul_nonneg (by norm_num) (G.p0 a)
  low s := by
    cases s with
    | none => exact le_rfl
    | some a =>
      change p G a ≤ 2 * p G a
      linarith only [show 0 ≤ p G a from mul_nonneg (by norm_num) (G.p0 a)]
  high s := by
    cases s with
    | none => exact Or.inr (by rintro (_|a) <;> simp)
    | some a => exact Or.inl le_rfl
  room := by
    simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,← mul_sum,widths,weights]
    linarith
  early a := by
    cases a with
    | none => exact Nat.zero_lt_succ _
    | some a => exact Nat.succ_lt_succ (G.early a)
  after i a s ha hs he := by
    cases a <;> cases s <;> simp only [Option.elim_none,Option.elim_some] at ha hs he ⊢
    · exact F.after _ _ ha hs
    · omega
    exact G.after _ _ _ ha hs (Nat.le_of_succ_le_succ he)
  fit a := by
    rw [Fintype.sum_option,weights]
    cases a with
    | none =>
      have h : ((none : Option A).elim ((none : Option A).elim True F.due)
          (fun a => (none : Option A).elim False (G.charge a))) := trivial
      rw [ite_eq_left h,mul_one]
      exact F.fit
    | some a =>
      have h : ¬((some a).elim ((none : Option A).elim True F.due)
          (fun b => (none : Option A).elim False (G.charge b))) := id
      rw [ite_eq_right h,mul_zero,zero_add]
      exact fit G a

open scoped Classical in
theorem grow_bound (hr : price (15 / 4) (5 / 2) r)
    (ht : 1 - F.z ≤ ∑ i, w G i * (if F.act i then 1 else 0)) :
    (1 - r - F.z) * F.z ≤ 21/4 - 9 * (1 - c) := by
  have he := (grow G F).restrict hr
  have he' : (grow G F).R =
      F.z * (∑ i, w G i * (if F.act i then 1 else 0)) + reward G := by
    simp only [Schedule.R,Schedule.t,grow,Fintype.sum_option,Option.elim_none,Option.elim_some,
      reward,t]
    rfl
  have hb : (grow G F).b = F.z + 3 := by
    simp only [Schedule.b,grow,Fintype.sum_option,Option.elim_none,Option.elim_some,widths]
  rw [he',hb,show (grow G F).W = 3 from weights G] at he
  linarith only [he,mul_le_mul_of_nonneg_left ht F.z0,earn G]

end TopKVoting.SparsePerturb
