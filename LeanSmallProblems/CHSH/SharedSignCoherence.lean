module
public import LeanSmallProblems.CHSH.SharedSignPVM

/-! # Coherence loss forced by the total probability of other letters -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [Fintype I] [Fintype J]

theorem series_sq (f g : I → H) :
    (∑ i, ⟪f i, g i⟫) ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) * ∑ i, ‖g i‖ ^ 2 := by
  refine le_trans (sq_le_sq.mpr ?_) (sum_mul_sq_le_sq_mul_sq univ
    (fun i => ‖f i‖) (fun i => ‖g i‖))
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun _ _ => abs_real_inner_le_norm _ _).trans (le_abs_self _))

theorem two_series (f g : I → H) (u w : J → H) :
    ((∑ i, ⟪f i, g i⟫) + ∑ j, ⟪u j, w j⟫) ^ 2 ≤
      ((∑ i, ‖f i‖ ^ 2) + ∑ j, ‖u j‖ ^ 2) * ((∑ i, ‖g i‖ ^ 2) + ∑ j, ‖w j‖ ^ 2) := by
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
    series_sq (Sum.elim f u) (Sum.elim g w)

namespace Arm
variable (A : Arm I H) (v : H)

def residual (i : I) := (A.click i).neg.op ((A.piece i).op v)

theorem residual_inside (i : I) : (A.piece i).op (A.residual v i) = A.residual v i := by
  rw [residual, Event.neg_apply, map_sub, ← A.comm, Event.sq]

theorem residual_test (i : I) (w : H) :
    ⟪A.residual v i,(A.piece i).op w⟫ = ⟪A.residual v i,w⟫ := by
  rw [← Event.adj, A.residual_inside]

theorem score_split :
    (∑ i, ⟪A.first.op ((A.piece i).op v), (A.click i).op (A.first.op v)⟫) +
    (∑ i, ⟪A.residual v i, (A.piece i).op (A.first.op v)⟫) =
      ⟪A.group.op v, A.first.op v⟫ := by
  rw [← sum_add_distrib, ← A.total v, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [A.residual_test, A.first.adj, ← A.commFirst, Event.sq, ← Event.adj,
    residual, Event.neg_apply, inner_sub_left]
  ring

def otherScore : ℝ :=
  ∑ i, ⟪A.first.neg.op ((A.piece i).op v), (A.click i).op (A.group.op v)⟫

theorem otherEnergy :
    ∑ i, ‖A.first.neg.op ((A.piece i).op v)‖ ^ 2 = ‖A.group.op v‖^2 - A.dephased v := by
  apply eq_sub_of_add_eq'
  rw [dephased, ← sum_add_distrib]
  simp_rw [Event.pythag, A.energy]

theorem clicked_inner (i : I) :
    ⟪(A.piece i).op v, (A.click i).op (A.group.op v)⟫ =
    ‖(A.click i).op ((A.piece i).op v)‖^2 := by
  rw [← (A.piece i).both, ← A.comm, A.inside, Event.right]

theorem other_split :
    A.otherScore v = A.hit v - ‖A.first.op (A.group.op v)‖^2 +
      ∑ i, ⟪A.residual v i,(A.piece i).op (A.first.op (A.group.op v))⟫ := by
  rw [← A.first.right, ← A.total v, sum_inner, A.total v, otherScore,
    hit, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [A.residual_test, Event.neg_apply, inner_sub_left, A.clicked_inner, A.first.adj,
    ← A.commFirst, ← Event.adj, residual, Event.neg_apply, inner_sub_left]
  ring

theorem other_lower :
    2 * A.hit v ≤ 2 * A.otherScore v + 3 * ‖A.first.op (A.group.op v)‖^2 + A.miss v := by
  have h := sum_nonneg (s := univ) fun (i : I) _ =>
    sq_nonneg ‖A.residual v i + (A.piece i).op (A.first.op (A.group.op v))‖
  simp_rw [norm_add_sq_real, sum_add_distrib, ← mul_sum, A.energy] at h
  rw [A.other_split, miss]
  unfold residual at *
  linarith only [h, A.group.contract (A.first.op (A.group.op v))]

end Arm

namespace Pair
variable (A : Pair I J H) (v : H)

theorem split_estimate :
    ‖A.diff v‖ ^ 2 ≤ √(A.Z v * A.U v) + √(A.L v * ‖A.diff v‖ ^ 2) := by
  have t := two_series (fun i => A.a.first.op ((A.a.piece i).op v))
    (fun i => (A.a.click i).op (A.a.first.op v))
    (fun j => A.b.first.op ((A.b.piece j).op v))
    (fun j => (A.b.click j).op (A.b.first.op v))
  have w := two_series (A.a.residual v) (fun i => (A.a.piece i).op (A.a.first.op v))
    (A.b.residual v) (fun j => (A.b.piece j).op (A.b.first.op v))
  rw [A.a.energy, A.b.energy, A.grouped] at w
  unfold Z U L Arm.dephased Arm.wrong Arm.miss
  have s := Real.le_sqrt_of_sq_le t
  have g := Real.le_sqrt_of_sq_le w
  have l := A.a.score_split v
  have r := A.b.score_split v
  unfold Arm.residual at g l r
  linarith only [s,g,l,r,A.grouped_inner v]

theorem Z_le : A.Z v ≤ ‖v‖^2 := by
  rw [← A.total]
  exact add_le_add (A.a.dephased_le _) (A.b.dephased_le _)

theorem other_sq :
    (A.a.otherScore v + A.b.otherScore v)^2 ≤
      (‖v‖^2 - A.Z v) * (‖v‖^2 + A.V v) := by
  have t := two_series (fun i => A.a.first.neg.op ((A.a.piece i).op v))
    (fun i => (A.a.click i).op (A.a.group.op v))
    (fun j => A.b.first.neg.op ((A.b.piece j).op v))
    (fun j => (A.b.click j).op (A.b.group.op v))
  rw [A.a.otherEnergy, A.b.otherEnergy, A.a.clicked, A.b.clicked] at t
  apply t.trans
  have h : ‖A.a.group.op v‖ ^ 2 - A.a.dephased v +
      (‖A.b.group.op v‖ ^ 2 - A.b.dephased v) = ‖v‖ ^ 2 - A.Z v := by
    unfold Z
    linarith only [A.total v]
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (A.Z_le v))
  unfold V
  linarith only [A.a.partition v, A.b.partition v, A.total v,
    A.a.miss_nonneg v, A.b.miss_nonneg v]

/-- Unlike a bound using only the individual tests, this estimate retains
the denominator 1 + V. It stays effective for large V. -/
theorem dephasing (hv : ‖v‖ ^ 2 = 1) :
    A.Z v * (1 + A.V v) ≤ A.V v + 3 * (A.L v + ‖A.diff v‖ ^ 2) := by
  have h := A.other_sq v
  rw [hv] at h
  have ht := A.total v
  rw [hv] at ht
  have h' : 2 * (A.a.otherScore v + A.b.otherScore v) ≥
      2 - 3 * (A.L v + ‖A.diff v‖ ^ 2) := by
    unfold L
    linarith only [ht, A.a.partition v, A.b.partition v, A.a.other_lower v,
      A.b.other_lower v, A.grouped' v]
  linarith only [h, h', sq_nonneg (1 - (A.a.otherScore v + A.b.otherScore v))]

end Pair

end CHSH.Quantum.Shared.SignQuantum
