module
public import LeanSmallProblems.CHSH.Shared

/-! # Two groups of outcomes, with a separate binary test per outcome -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- No completeness or dimension restriction. Complex models can be realified. -/
structure Event (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  op : H →ₗ[ℝ] H
  adj : ∀ x y, ⟪op x, y⟫ = ⟪x, op y⟫
  sq : ∀ x, op (op x) = op x

namespace Event
variable (A : Event H) (x y : H)

def neg : Event H where
  op := LinearMap.id - A.op
  adj x y := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right, A.adj]
  sq x := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, A.sq, sub_self, sub_zero]

@[simp] theorem neg_apply : A.neg.op x = x - A.op x := rfl

theorem both : ⟪A.op x, A.op y⟫ = ⟪A.op x, y⟫ := by rw [A.adj, A.sq, A.adj x y]

theorem both' : ⟪A.op x, A.op y⟫ = ⟪x, A.op y⟫ := by rw [A.adj, A.sq]

theorem left : ⟪A.op x,x⟫ = ‖A.op x‖ ^ 2 :=
  (A.both x x).symm.trans (real_inner_self_eq_norm_sq _)

theorem right : ⟪x,A.op x⟫ = ‖A.op x‖ ^ 2 := (A.adj x x).symm.trans (A.left x)

theorem pythag : ‖A.op x‖ ^ 2 + ‖A.neg.op x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← A.left, ← A.neg.left, neg_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

theorem contract : ‖A.op x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  linarith only [A.pythag x, sq_nonneg ‖A.neg.op x‖]

theorem split : ⟪A.op x,A.op y⟫ + ⟪A.neg.op x,A.neg.op y⟫ = ⟪x,y⟫ := by
  rw [A.both, A.neg.both, neg_apply, inner_sub_left]
  ring

theorem reflect : ‖(2:ℝ) • A.op x - x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, A.left,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem pair (B : Event H) :
    ‖A.op (B.op x)‖^2 + ‖A.neg.op (B.neg.op x)‖^2 = ‖A.op x + B.op x - x‖^2 := by
  have h := A.pythag (B.neg.op x)
  rw [neg_apply (A := B), map_sub, norm_sub_sq_real] at h
  have k := B.pythag x
  rw [neg_apply (A := B)] at k
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, A.left, B.left]
  rw [A.both] at h
  rw [B.neg_apply]
  linarith

theorem pair_inner (B : Event H) :
    ⟪A.op x, B.op x⟫ + ⟪A.neg.op x, B.neg.op x⟫ = ‖A.op x + B.op x - x‖^2 := by
  rw [neg_apply, neg_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    A.left, B.left, B.right]
  ring

end Event

variable [Fintype I] [Fintype J]

/-- The first question and the group of letters use different measurements.
There is no commutation hypothesis between two clicks. -/
structure Arm (I H : Type*) [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  group : Event H
  first : Event H
  piece : I → Event H
  click : I → Event H
  total : ∀ v, ∑ i, (piece i).op v = group.op v
  inside : ∀ i v, (piece i).op (group.op v) = (piece i).op v
  comm : ∀ i j v, (click i).op ((piece j).op v) = (piece j).op ((click i).op v)
  commFirst : ∀ i v, (click i).op (first.op v) = first.op ((click i).op v)

namespace Arm

variable (A : Arm I H) (v : H)

def miss : ℝ := ∑ i, ‖(A.click i).neg.op ((A.piece i).op v)‖ ^ 2
def hit : ℝ := ∑ i, ‖(A.click i).op ((A.piece i).op v)‖ ^ 2
def wrong : ℝ := ∑ i, ‖(A.click i).op (A.first.op v)‖ ^ 2
def cross : ℝ := ∑ i, ‖(A.click i).op ((A.piece i).neg.op (A.group.op v))‖ ^ 2
def dephased : ℝ := ∑ i, ‖A.first.op ((A.piece i).op v)‖ ^ 2

theorem commGroup (i : I) :
    (A.click i).op (A.group.op v) = A.group.op ((A.click i).op v) := by
  rw [← A.total, ← A.total, map_sum]
  exact sum_congr rfl fun j _ => A.comm i j v

theorem energy : ∑ i, ‖(A.piece i).op v‖ ^ 2 = ‖A.group.op v‖ ^ 2 := by
  simp_rw [← Event.left, ← sum_inner, A.total]

theorem partition : A.hit v + A.miss v = ‖A.group.op v‖ ^ 2 := by
  rw [hit, miss, ← sum_add_distrib]
  simp_rw [Event.pythag, A.energy]

theorem clicked :
    ∑ i, ‖(A.click i).op (A.group.op v)‖ ^ 2 = A.hit v + A.cross v := by
  rw [hit, cross, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := (A.piece i).pythag ((A.click i).op (A.group.op v))
  rw [Event.neg_apply, ← A.comm i i, A.inside, ← map_sub] at h
  rw [Event.neg_apply, A.inside]
  exact h.symm

theorem miss_nonneg : 0 ≤ A.miss v := sum_nonneg fun _ _ => sq_nonneg _
theorem cross_nonneg : 0 ≤ A.cross v := sum_nonneg fun _ _ => sq_nonneg _
theorem wrong_nonneg : 0 ≤ A.wrong v := sum_nonneg fun _ _ => sq_nonneg _
theorem dephased_nonneg : 0 ≤ A.dephased v := sum_nonneg fun _ _ => sq_nonneg _

theorem dephased_le : A.dephased v ≤ ‖A.group.op v‖ ^ 2 := by
  rw [← A.energy v]
  exact sum_le_sum fun _ _ => A.first.contract _

end Arm

structure Pair (I J H : Type*) [Fintype I] [Fintype J] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  a : Arm I H
  b : Arm J H
  otherGroup : b.group = a.group.neg
  otherFirst : b.first = a.first.neg

namespace Pair
variable (A : Pair I J H) (v : H)
def diff := A.a.first.op v + A.a.group.op v - v
def U := A.a.wrong v + A.b.wrong v
def L := A.a.miss v + A.b.miss v
def V := A.a.cross v + A.b.cross v
def Z := A.a.dephased v + A.b.dephased v

theorem total : ‖A.a.group.op v‖^2 + ‖A.b.group.op v‖^2 = ‖v‖^2 := by
  rw [A.otherGroup, Event.pythag]

theorem totalFirst : ‖A.a.first.op v‖^2 + ‖A.b.first.op v‖^2 = ‖v‖^2 := by
  rw [A.otherFirst, Event.pythag]

theorem grouped :
    ‖A.a.group.op (A.a.first.op v)‖^2 + ‖A.b.group.op (A.b.first.op v)‖^2 = ‖A.diff v‖^2 := by
  rw [diff, A.otherGroup, A.otherFirst, Event.pair, add_comm (A.a.group.op v)]

theorem grouped' :
    ‖A.a.first.op (A.a.group.op v)‖^2 + ‖A.b.first.op (A.b.group.op v)‖^2 = ‖A.diff v‖^2 := by
  rw [diff, A.otherGroup, A.otherFirst, Event.pair]

theorem grouped_inner :
    ⟪A.a.group.op v,A.a.first.op v⟫ + ⟪A.b.group.op v,A.b.first.op v⟫ = ‖A.diff v‖^2 := by
  rw [diff, A.otherGroup, A.otherFirst, Event.pair_inner, add_comm (A.a.group.op v)]

theorem U_nonneg : 0 ≤ A.U v := add_nonneg (A.a.wrong_nonneg v) (A.b.wrong_nonneg v)
theorem L_nonneg : 0 ≤ A.L v := add_nonneg (A.a.miss_nonneg v) (A.b.miss_nonneg v)
theorem V_nonneg : 0 ≤ A.V v := add_nonneg (A.a.cross_nonneg v) (A.b.cross_nonneg v)
theorem Z_nonneg : 0 ≤ A.Z v := add_nonneg (A.a.dephased_nonneg v) (A.b.dephased_nonneg v)

end Pair

end CHSH.Quantum.Shared.SignQuantum
