module
public import LeanSmallProblems.CHSH.CenteredActive

/-! # Recover the total active triple from calibrated pair and complementary cuts -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

namespace Column

variable {A : Column J}

def InnerRow (A : Column J) : Prop :=
  ∀ j k, j ≠ k → A.w j + A.w k ≤ min A.u (A.mass - A.u)

omit [DecidableEq J] in
theorem inner_flip (h : A.InnerRow) : A.flip.InnerRow := by
  intro j k hjk
  simp only [flip, mass, sub_sub_cancel, min_comm]
  exact h j k hjk

omit [DecidableEq J] in
theorem active_flip (h : A.Active) : A.flip.Active :=
  ⟨sub_pos.mpr h.2.1, sub_lt_self _ h.1, h.2.2⟩

def curve (A : Column J) (j k : J) : ℝ :=
    A.score {j, k} - A.score {j} - A.score {k}

theorem curve_eq (A : Column J) {j k : J} (hne : j ≠ k) :
    A.curve j k = max 0 (A.w j + A.w k - (A.mass - A.u))
      - max 0 (A.w j - (A.mass - A.u)) - max 0 (A.w k - (A.mass - A.u)) := by
  simp only [curve, score_eq, sum_singleton, sum_pair hne]
  ring

theorem curve_nonneg (h : A.Valid) {j k : J} (hne : j ≠ k) : 0 ≤ A.curve j k := by
  rw [curve_eq A hne]
  have := h.bound
  have := h.1 j
  have := h.1 k
  grind

theorem InnerRow.curve_zero (h : A.InnerRow) (ha : A.Valid) {j k : J} (hne : j ≠ k) :
    A.curve j k = 0 := by
  rw [curve_eq A hne]
  have h1 := le_trans (h j k hne) (min_le_right _ _)
  have := ha.1 j
  have := ha.1 k
  grind

theorem active_small (hl : A.Active)
    (hc : ∀ j k, j ≠ k → A.curve j k = 0) (j : J) : A.w j ≤ A.mass - A.u := by
  obtain ⟨k,hn,hp⟩ := hl.2.2 j
  have he := hc j k hn.symm
  rw [curve_eq A hn.symm] at he
  have := hl.2.1
  grind

theorem singleton {j : J} (h : A.w j ≤ A.mass - A.u) : A.score {j} = -A.z j := by
  rw [score_eq, sum_singleton, sum_singleton, max_eq_left (sub_nonpos.mpr h), zero_sub]

theorem compl_singleton {j : J} (ha : A.Valid) (h : A.w j ≤ A.u) :
    A.score {j}ᶜ = A.z j - A.w j := by
  rw [(ha.cut _).2, sum_singleton, sum_singleton, max_eq_right (sub_nonneg.mpr h)]
  ring

omit [DecidableEq J] in
theorem InnerRow.single [Nontrivial J] (h : A.InnerRow) (ha : A.Valid) (j : J) :
    A.w j ≤ A.u ∧ A.w j ≤ A.mass - A.u := by
  obtain ⟨k,hk⟩ := exists_ne j
  exact le_min_iff.mp ((le_add_of_nonneg_right (ha.1 k)).trans (h _ _ hk.symm))

end Column

theorem flat_below {A : Column J} {f : I → Column J}
    (h : ∀ i, (f i).Valid) (ha : A.Valid) (hi : A.InnerRow)
    (he : ∀ U, profile f U = A.score U) (i : I) (hl : (f i).Active) (j : J) :
    (f i).w j ≤ (f i).mass - (f i).u := by
  apply Column.active_small hl _ j
  intro p q hn
  have hs : ∑ l, (f l).curve p q = 0 := by
    simp only [Column.curve, sum_sub_distrib]
    change profile f {p, q} - profile f {p} - profile f {q} = 0
    rw [he, he, he]
    exact hi.curve_zero ha hn
  exact (sum_eq_zero_iff_of_nonneg (fun l _ => Column.curve_nonneg (h l) hn)).mp
    hs i (mem_univ _)

theorem flat_above {A : Column J} {f : I → Column J}
    (h : ∀ i, (f i).Valid) (ha : A.Valid) (hi : A.InnerRow)
    (he : ∀ U, profile f U = A.score U) (i : I) (hl : (f i).Active) (j : J) :
    (f i).w j ≤ (f i).u := by
  have h0 (U : Finset J) : profile (fun l => (f l).flip) U = A.flip.score U := by
    simp only [profile, fun l => (h l).flip_score, ha.flip_score]
    exact he _
  have ht := flat_below (fun l => (h l).flip) ha.flip (Column.inner_flip hi)
    h0 i (Column.active_flip hl) j
  simpa only [Column.flip, Column.mass, sub_sub_cancel] using ht

open scoped Classical in
def active (f : I → Column J) := univ.filter fun i => (f i).Active

omit [DecidableEq J] in
theorem active_mem {f : I → Column J} {i : I} :
    i ∈ active f ↔ (f i).Active := by simp [active]

theorem active_sum {f : I → Column J} (h : ∀ i, (f i).Valid) (U : Finset J) :
    ∑ i ∈ active f, (f i).score U = profile f U := by
  exact sum_subset (subset_univ _) fun i _ hi => (h i).neutral (mt active_mem.mpr hi) U

theorem recover [Nontrivial J] {A : Column J} {f : I → Column J}
    (h : ∀ i, (f i).Valid) (ha : A.Valid) (hi : A.InnerRow)
    (he : ∀ U, profile f U = A.score U) :
    (∑ i ∈ active f, (f i).u) = A.u ∧
    (∀ j, ∑ i ∈ active f, (f i).w j = A.w j) ∧
    ∀ j, ∑ i ∈ active f, (f i).z j = A.z j := by
  have hz (j : J) : ∑ i ∈ active f, (f i).z j = A.z j := by
    have eqn := (active_sum h {j}).trans (he _)
    rw [sum_congr rfl (fun i hli => Column.singleton
      (flat_below h ha hi he i (active_mem.mp hli) j)), sum_neg_distrib,
      Column.singleton (hi.single ha j).2, neg_inj] at eqn
    exact eqn
  refine ⟨?_, fun j => ?_, hz⟩
  · simp_rw [← fun i => (h i).2.1]
    rw [sum_comm]
    simp_rw [hz]
    exact ha.2.1
  have eqn := (active_sum h {j}ᶜ).trans (he _)
  rw [sum_congr rfl (fun i hli => Column.compl_singleton (h i)
    (flat_above h ha hi he i (active_mem.mp hli) j)), sum_sub_distrib,
    Column.compl_singleton ha (hi.single ha j).1, hz] at eqn
  exact sub_right_injective.eq_iff.mp eqn

end CHSH.Centered
