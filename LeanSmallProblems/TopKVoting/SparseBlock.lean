module

public import LeanSmallProblems.TopKVoting.SparseThreshold

/-! # Independent blocks with unnormalised voter and reference mass

Positions count down, with zero denoting omission. On foreign names
a block sees only the omitted reference. Thus the cost of a disjoint
union adds even when the voter masses do not match the reference masses.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseBlock
open SparseCover SparseReplicas SparseThreshold

structure Block where
  A : Type
  V : Type
  [fa : Fintype A]
  [fv : Fintype V]
  key : V → A → ℕ
  w : V → ℝ
  p : A → ℝ
  u : A → ℝ
  x : A → A → ℝ
  I : V → A → ℝ
  w0 : ∀ i, 0 ≤ w i
  p0 : ∀ s, 0 ≤ p s
  u0 : ∀ a, 0 ≤ u a
  x0 : ∀ s a, 0 ≤ x s a
  I0 : ∀ i s, 0 ≤ I i s
  cover : ∀ i, 1 ≤ ∑ a, if 0 < key i a then u a else 0
  col : ∀ a, (∑ s, p s) + (∑ i, w i * (if 0 < key i a then 1 else 0)) ≤ ∑ s, x s a
  ref : ∀ i s a, 0 < key i a → x s a - p s ≤ I i s
  front : ∀ i s a, 0 < key i a → key i s ≤ key i a → x s a ≤ I i s
  order : ∀ i s a b, 0 < key i a → key i b ≤ key i a → x s a - x s b ≤ I i s

attribute [instance] Block.fa Block.fv

namespace Block
variable (P Q : Block)

def W := ∑ i, P.w i
def b := ∑ s, P.p s
def T := ∑ a, P.u a
def E := ∑ s, ∑ i, P.w i * (P.I i s - P.p s)

lemma W0 : 0 ≤ P.W := sum_nonneg fun i _ => P.w0 i
lemma b0 : 0 ≤ P.b := sum_nonneg fun s _ => P.p0 s
lemma T0 : 0 ≤ P.T := sum_nonneg fun a _ => P.u0 a

lemma first (i : P.V) : ∃ a, 0 < P.key i a ∧ ∀ s, P.key i s ≤ P.key i a := by
  have h : ∃ a, 0 < P.key i a := by
    by_contra! h
    have hu := P.cover i
    simp [not_lt.mpr (h _)] at hu
    norm_num at hu
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,_,hs⟩ := exists_max_image univ (P.key i) ⟨a,mem_univ _⟩
  exact ⟨s,ha.trans_le (hs a (mem_univ _)),fun t => hs t (mem_univ _)⟩

lemma row (i : P.V) : 0 ≤ ∑ s, (P.I i s - P.p s) := by
  obtain ⟨a,ha,h⟩ := P.first i
  rw [sum_sub_distrib,sub_nonneg]
  exact (le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (P.w0 j) (by split <;> norm_num))).trans
      ((P.col a).trans (sum_le_sum fun s _ => P.front _ _ _ ha (h s)))

lemma E0 : 0 ≤ P.E := by
  unfold E
  rw [sum_comm]
  exact sum_nonneg fun i _ => by rw [← mul_sum]; exact mul_nonneg (P.w0 i) (P.row i)

lemma T1 (hw : 0 < P.W) : 1 ≤ P.T := by
  have : Nonempty P.V := by
    by_contra! h
    simp [W] at hw
  obtain ⟨i⟩ := this
  exact (P.cover i).trans (sum_le_sum fun a _ => by split <;> first | exact le_rfl | exact P.u0 a)

def join : Block where
  A := P.A ⊕ Q.A
  V := P.V ⊕ Q.V
  key := Sum.elim (fun i => Sum.elim (P.key i) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (Q.key i))
  w := Sum.elim P.w Q.w
  p := Sum.elim P.p Q.p
  u := Sum.elim P.u Q.u
  x := Sum.elim (fun s => Sum.elim (P.x s) (fun _ => P.p s))
    (fun s => Sum.elim (fun _ => Q.p s) (Q.x s))
  I := Sum.elim (fun i => Sum.elim (P.I i) Q.p)
    (fun i => Sum.elim P.p (Q.I i))
  w0 i := by cases i <;> [apply P.w0; apply Q.w0]
  p0 s := by cases s <;> [apply P.p0; apply Q.p0]
  u0 a := by cases a <;> [apply P.u0; apply Q.u0]
  x0 s a := by cases s <;> cases a <;> first | apply P.x0 | apply P.p0 | apply Q.p0 | apply Q.x0
  I0 i s := by cases i <;> cases s <;> first | apply P.I0 | apply Q.p0 | apply P.p0 | apply Q.I0
  cover i := by
    cases i with
    | inl i =>
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,lt_self_iff_false,ite_false,
        sum_const_zero,add_zero]
      exact P.cover i
    | inr i =>
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,lt_self_iff_false,ite_false,
        sum_const_zero,zero_add]
      exact Q.cover i
  col a := by
    cases a with
    | inl a =>
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,lt_self_iff_false,ite_false,
        mul_zero,sum_const_zero,add_zero]
      rw [add_right_comm]; exact add_le_add_left (P.col a) _
    | inr a =>
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,lt_self_iff_false,ite_false,
        mul_zero,sum_const_zero,zero_add]
      rw [add_assoc]; exact add_le_add_right (Q.col a) _
  ref i s a ha := by
    cases i <;> cases s <;> cases a <;>
      simp only [Sum.elim_inl,Sum.elim_inr,lt_self_iff_false,sub_self] at ha ⊢ <;>
      first | apply P.p0 | apply Q.p0 | apply P.ref _ _ _ ha | apply Q.ref _ _ _ ha
  front i s a ha hs := by
    cases i <;> cases s <;> cases a <;>
      simp only [Sum.elim_inl,Sum.elim_inr,lt_self_iff_false,le_refl] at ha hs ⊢ <;>
      first | apply P.front _ _ _ ha hs | apply Q.front _ _ _ ha hs
  order i s a b ha hb := by
    cases i <;> cases s <;> cases a <;> cases b <;>
      simp only [Sum.elim_inl,Sum.elim_inr,lt_self_iff_false,sub_self] at ha hb ⊢ <;>
      first | apply P.p0 | apply Q.p0
            | exact sub_le_self _ (P.x0 _ _) | exact sub_le_self _ (Q.x0 _ _)
            | apply P.order _ _ _ _ ha hb | apply Q.order _ _ _ _ ha hb
            | apply P.ref _ _ _ ha | apply Q.ref _ _ _ ha

lemma join_W : (P.join Q).W = P.W + Q.W := by
  exact Fintype.sum_sum_type (Sum.elim P.w Q.w)
lemma join_b : (P.join Q).b = P.b + Q.b := by
  exact Fintype.sum_sum_type (Sum.elim P.p Q.p)
lemma join_T : (P.join Q).T = P.T + Q.T := by
  exact Fintype.sum_sum_type (Sum.elim P.u Q.u)
lemma join_E : (P.join Q).E = P.E + Q.E := by
  change (∑ s : P.A ⊕ Q.A, ∑ i : P.V ⊕ Q.V, (P.join Q).w i *
    ((P.join Q).I i s - (P.join Q).p s)) = _
  simp only [Fintype.sum_sum_type]
  simp [join,E]

variable {r : ℝ}

def scale (hr : 0 ≤ r) : Block where
  A := P.A
  V := P.V
  key := P.key
  w i := r * P.w i
  p s := r * P.p s
  u := P.u
  x s a := r * P.x s a
  I i s := r * P.I i s
  w0 i := mul_nonneg hr (P.w0 i)
  p0 s := mul_nonneg hr (P.p0 s)
  u0 := P.u0
  x0 s a := mul_nonneg hr (P.x0 s a)
  I0 i s := mul_nonneg hr (P.I0 i s)
  cover := P.cover
  col a := by
    simp only [mul_assoc,← mul_sum,← mul_add]
    exact mul_le_mul_of_nonneg_left (P.col a) hr
  ref i s a ha := by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (P.ref i s a ha) hr
  front i s a ha hs := mul_le_mul_of_nonneg_left (P.front i s a ha hs) hr
  order i s a b ha hb := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (P.order i s a b ha hb) hr

lemma scale_W (hr : 0 ≤ r) : (P.scale hr).W = r * P.W := by
  exact (mul_sum _ _ _).symm
lemma scale_b (hr : 0 ≤ r) : (P.scale hr).b = r * P.b := by
  exact (mul_sum _ _ _).symm
lemma scale_T (hr : 0 ≤ r) : (P.scale hr).T = P.T := rfl
lemma scale_E (hr : 0 ≤ r) : (P.scale hr).E = r^2 * P.E := by
  simp only [E,scale,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Block
end TopKVoting.SparseBlock
