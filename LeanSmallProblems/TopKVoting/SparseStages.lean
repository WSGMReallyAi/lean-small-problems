module

public import LeanSmallProblems.TopKVoting.SparseSlope

/-! # Realising a collection of paid stages

open scoped Classical in
A stage may run at half height if it is the only name charged for
that stage. Positive activity then forces the stage to precede every
other reported name. A last name covers every voter.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseStages
open SparseBlock SparseSlope

open scoped Classical in
structure Schedule (A V : Type) [Fintype A] [Fintype V] where
  w : V → ℝ
  p : A → ℝ
  H : A → ℝ
  act : V → A → Prop
  due : A → A → Prop
  rank : A → ℕ
  last : ℕ
  w0 : ∀ i, 0 ≤ w i
  p0 : ∀ s, 0 ≤ p s
  low : ∀ s, p s ≤ H s
  high : ∀ s, 2 * p s ≤ H s ∨ ∀ a, due a s → a = s
  room : (∑ s, H s) ≤ (∑ s, p s) + ∑ i, w i
  early : ∀ a, rank a < last
  after : ∀ i a s, act i a → act i s → rank a ≤ rank s → due a s
  fit : ∀ a, (∑ i, w i * (if act i a then 1 else 0)) +
    (∑ s, p s * (if due a s then 1 else 0)) ≤ ∑ i, w i

namespace Schedule
variable {A V : Type} [Fintype A] [Fintype V] (G : Schedule A V)

def W := ∑ i, G.w i
def b := ∑ s, G.p s
open scoped Classical in
def t (a : A) := ∑ i, G.w i * (if G.act i a then 1 else 0)
def R := ∑ s, G.p s * G.t s
def rem := G.b + G.W - ∑ s, G.H s

lemma rem0 : 0 ≤ G.rem := sub_nonneg.mpr G.room

open scoped Classical in
def key (i : V) : Option A → ℕ
  | none => 1
  | some a => if G.act i a then G.last + 1 - G.rank a else 0

open scoped Classical in
lemma seen (i : V) (a : A) : 0 < G.key i (some a) ↔ G.act i a := by
  have := G.early a
  simp only [key]
  split <;> simp_all only [lt_self_iff_false,iff_true]
  omega

open scoped Classical in
def X (s : A) : Option A → ℝ
  | none => G.H s
  | some a => G.H s - G.p s * (if G.due a s then 1 else 0)

open scoped Classical in
def I (i : V) (s : A) := G.H s - G.p s * (if G.act i s then 1 else 0)

open scoped Classical in
lemma box (s : A) (a : Option A) : G.H s - G.p s ≤ G.X s a ∧ G.X s a ≤ G.H s := by
  cases a with
  | none => exact ⟨sub_le_self _ (G.p0 s),le_rfl⟩
  | some a =>
    simp only [X]
    split <;> simp [G.p0]

open scoped Classical in
lemma bounds (i : V) (s : A) : G.H s - G.p s ≤ G.I i s ∧ 0 ≤ G.I i s := by
  unfold I
  split <;> simp [G.p0,G.low,(G.p0 s).trans (G.low s)]

open scoped Classical in
lemma front (i : V) (s : A) (a : Option A)
    (ha : 0 < G.key i a) (hs : G.key i (some s) ≤ G.key i a) : G.X s a ≤ G.I i s := by
  by_cases h : G.act i s
  · have h₁ := G.early s
    cases a with
    | none => rw [key,key,ite_eq_left h] at hs; omega
    | some a =>
      have h₂ := (G.seen i a).mp ha
      rw [key,key,ite_eq_left h,ite_eq_left h₂] at hs
      have he := G.after i a s h₂ h (by omega)
      simp only [X,I,ite_eq_left he,ite_eq_left h,le_refl]
  simpa only [I,ite_eq_right h,mul_zero,sub_zero] using (G.box s a).2

open scoped Classical in
lemma order (i : V) (s : A) (a b : Option A)
    (ha : 0 < G.key i a) (hb : G.key i b ≤ G.key i a) : G.X s a - G.X s b ≤ G.I i s := by
  rcases G.high s with h|h
  · linarith only [h,(G.box s a).2,(G.box s b).1,(G.bounds i s).1]
  have h₀ := (G.bounds i s).2
  cases b with
  | none => exact (sub_nonpos.mpr (G.box s a).2).trans h₀
  | some b =>
    by_cases he : G.due b s
    · obtain rfl := h b he
      exact (sub_le_self _ ((sub_nonneg.mpr (G.low _)).trans (G.box _ _).1)).trans
        (G.front i _ _ ha hb)
    rw [X,ite_eq_right he,mul_zero,sub_zero]
    exact (sub_nonpos.mpr (G.box s a).2).trans h₀

open scoped Classical in
def block : Block where
  A := Option A
  V := V
  key := G.key
  w := G.w
  p s := s.elim 0 G.p
  u a := a.elim 1 (fun _ => 0)
  x s a := s.elim G.rem fun s => G.X s a
  I i s := s.elim G.rem (G.I i)
  w0 := G.w0
  p0 s := by cases s <;> [exact le_rfl; apply G.p0]
  u0 a := by cases a <;> [exact zero_le_one; exact le_rfl]
  x0 s a := by
    cases s with
    | none => exact G.rem0
    | some s => exact (sub_nonneg.mpr (G.low s)).trans (G.box s a).1
  I0 i s := by cases s <;> [exact G.rem0; exact (G.bounds i _).2]
  cover i := by
    simp only [Fintype.sum_option,Option.elim_some,Option.elim_none,key,Nat.zero_lt_one,
      ite_true,le_add_iff_nonneg_right]
    apply sum_nonneg
    intro a _
    split_ifs <;> norm_num
  col a := by
    simp only [Fintype.sum_option,Option.elim_some,Option.elim_none,zero_add,rem,b,W]
    cases a with
    | none => simp only [key,X,Nat.zero_lt_one,ite_true,mul_one]; linarith
    | some a =>
      simp only [seen,X,sum_sub_distrib]
      linarith only [G.fit a]
  ref i s a _ := by
    cases s with
    | none => exact (sub_zero G.rem).le
    | some s => exact (sub_le_sub_right (G.box s a).2 _).trans (G.bounds i s).1
  front i s a ha hs := by cases s <;> [exact le_rfl; exact G.front _ _ _ ha hs]
  order i s a b ha hb := by
    cases s with
    | none => exact (sub_self G.rem).le.trans G.rem0
    | some s => exact G.order i s a b ha hb

lemma mass : G.block.W = G.W ∧ G.block.b = G.b ∧ G.block.T = 1 := by
  refine ⟨rfl,?_,?_⟩
  · change (∑ s : Option A, s.elim (0:ℝ) G.p) = _
    simp [Fintype.sum_option,b]
  change (∑ a : Option A, a.elim (1:ℝ) (fun _ => 0)) = _
  simp [Fintype.sum_option]

lemma energy : G.block.E = G.W^2 - G.R := by
  change (∑ s : Option A, ∑ i, G.w i * (s.elim G.rem (G.I i) - s.elim 0 G.p)) = _
  have he (s : A) :
      (∑ i, G.w i * (G.I i s - G.p s)) = G.W * (G.H s - G.p s) - G.p s * G.t s := by
    simp only [t,W,sum_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold I; ring
  simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,sub_zero,he,
    ← sum_mul,sum_sub_distrib,← mul_sum,rem,W,b,R]
  ring

theorem restrict {r a d : ℝ} (hr : price d a r) :
    G.R ≤ G.W^2 + d - a * G.W + r * (G.b - G.W) := by
  obtain ⟨hw,hb,ht⟩ := G.mass
  have he := hr G.block
  rw [SparseSlope.cost,SparseSlope.delta,hw,hb,ht,G.energy] at he
  linarith

end Schedule
end TopKVoting.SparseStages
