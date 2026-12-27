module
public import LeanSmallProblems.CHSH.CenteredReadouts

/-! # Neutral answers, visible calibration and the support of a centered row -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

variable {J I : Type*} [Fintype J] [DecidableEq J]

namespace Column
variable {A : Column J}

omit [DecidableEq J] in
def Active (A : Column J) : Prop :=
  0 < A.u ∧ A.u < A.mass ∧ ∀ j, ∃ k, k ≠ j ∧ 0 < A.w k

theorem Valid.neutral (ha : A.Valid) (hn : ¬ A.Active) (U : Finset J) :
    A.score U = 0 := by
  have hw : -A.score U - A.score Uᶜ = 0 := by
    refine le_antisymm (not_lt.mp fun h => hn ?_) (ha.width_nonneg U)
    rw [ha.width U, lt_min_iff, lt_min_iff, lt_min_iff] at h
    refine ⟨h.1.1, sub_pos.mp h.1.2, fun j => ?_⟩
    by_cases hj : j ∈ U
    · obtain ⟨k,hk,hp⟩ := (sum_pos_iff_of_nonneg (fun k _ => ha.1 k)).mp h.2.2
      exact ⟨k, fun he => mem_compl.mp hk (he.symm ▸ hj), hp⟩
    · obtain ⟨k,hk,hp⟩ := (sum_pos_iff_of_nonneg (fun k _ => ha.1 k)).mp h.2.1
      exact ⟨k, fun he => hj (he ▸ hk), hp⟩
  have hc := ha.pin U
  rw [hw, mul_zero] at hc
  have : A.score U - A.score Uᶜ = 0 := by nlinarith
  linarith

theorem Valid.exists_width (ha : A.Valid) (h : A.Active) :
    ∃ j, 0 < - A.score {j} - A.score {j}ᶜ := by
  obtain ⟨j, -, hj⟩ := (sum_pos_iff_of_nonneg (s := univ)
    (fun k _ => ha.1 k)).mp (lt_trans h.1 h.2.1)
  obtain ⟨k,hk,hp⟩ := h.2.2 j
  use j
  rw [ha.width, sum_singleton]
  refine lt_min (lt_min h.1 (sub_pos.mpr h.2.1)) (lt_min hj ?_)
  exact sum_pos' (fun t _ => ha.1 t) ⟨k, by simp [hk], hp⟩

theorem score_eq (A : Column J) (U : Finset J) :
    A.score U = max 0 ((∑ j ∈ U, A.w j) - (A.mass - A.u)) - ∑ j ∈ U, A.z j := by
  have he : (∑ j ∈ U, A.w j) + ∑ j ∈ Uᶜ, A.w j = A.mass := sum_add_sum_compl _ _
  rw [score, raw]
  congr 2
  linarith

theorem Valid.flip_score (ha : A.Valid) (U : Finset J) :
    A.flip.score U = A.score Uᶜ := by
  rw [score_eq A.flip, (ha.cut U).2]
  simp only [Column.flip, mass, sum_sub_distrib]
  generalize (∑ j ∈ U, A.w j) = a
  generalize (∑ j ∈ U, A.z j) = b
  grind

end Column

variable [Fintype I]

def visible (f : I → Column J) (U : Finset J) := ∑ a, (f a).raw U

theorem profile_eq (f : I → Column J) (U : Finset J) :
    profile f U = visible f U - ∑ j ∈ U, (Column.whole f).z j := by
  simp only [profile, Column.score, visible, Column.whole, sum_sub_distrib]
  rw [sum_comm (f := fun i j => (f i).z j)]

theorem calibration {f : I → Column J} (h : ∀ i, (f i).Valid)
    (hc : ∀ j, visible f {j} + visible f {j}ᶜ = (Column.whole f).u) :
    ∀ i, ¬ (f i).Active := by
  intro i hi
  obtain ⟨j, hj⟩ := (h i).exists_width hi
  have hw : 0 < ∑ a, (- (f a).score {j} - (f a).score {j}ᶜ) :=
    sum_pos' (fun a _ => (h a).width_nonneg _) ⟨i, mem_univ _, hj⟩
  have he := (sum_add_sum_compl {j} (Column.whole f).z).trans (Column.Valid.merge h).2.1
  simp only [sum_sub_distrib, sum_neg_distrib] at hw
  change 0 < - profile f {j} - profile f {j}ᶜ at hw
  rw [profile_eq, profile_eq] at hw
  linarith only [he, hw, hc j]

theorem calibrated_profile {I' : Type*} [Fintype I'] {f : I → Column J}
    (h : ∀ i, (f i).Valid)
    (hc : ∀ j, visible f {j} + visible f {j}ᶜ = (Column.whole f).u)
    {g : I' → Column J} (he : Column.whole g = Column.whole f) (U : Finset J) :
    profile g U = visible g U - visible f U := by
  have h0 : profile f U = 0 :=
    sum_eq_zero fun a _ => (h a).neutral (calibration h hc a) U
  rw [profile_eq] at h0
  rw [profile_eq, he, ← sub_eq_zero.mp h0]

end CHSH.Centered
