module
public import LeanSmallProblems.CHSH.CenteredSlice

/-! # The common two-ratio resource bound for one angle and one letter -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Axis
variable {J : Type*} [Fintype J]

/-- The pivot letter l is shared. The two ratios may vary across rows. -/
structure Demand {J : Type*} [Fintype J] (l : J) where
  edge : Edge J
  r : ℝ
  s : ℝ
  ne : r ≠ s
  head : edge.ratio l = r
  tail : ∀ k, k ≠ l → edge.ratio k = s
  pos : 0 < r * (1 - s) / (r - s)
  lt : r * (1 - s) / (r - s) < 1

namespace Demand
variable {l : J} (d : Demand l)

def angle := d.r * (1 - d.s) / (d.r - d.s)

def need (c : ℝ) (j : J) : Point :=
  if d.angle = c then ray c d.s (d.edge.target.w j) else 0

end Demand

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : X → Type*} [∀ x, Fintype (A x)] {l : J}

namespace Strategy
variable (S : Strategy J H X A)

def Fits [DecidableEq J] (o i : X) (d : Demand l) : Prop :=
  ∀ U, visible (S.col i) U - visible (S.col o) U = d.edge.target.score U

def Calibrates [DecidableEq J] (o : X) : Prop :=
  ∀ j, visible (S.col o) {j} + visible (S.col o) {j}ᶜ = (Column.whole (S.col o)).u

variable [CompleteSpace H]

theorem common_piece (hs : S.Symmetric) (i : X) (c : ℝ) (l j : J) :
    ∑ a, S.B.piece l c j (S.op i a S.state) = S.B.piece l c j S.state := by
  simp only [Probe.piece, S.commSlice hs, ← S.commP, ← S.commQ]
  exact coords_sum (S.op i) (S.complete i) _ _ _

variable [DecidableEq J] {o i : X}

omit [CompleteSpace H] in
theorem fit_profile (ho : S.Calibrates o) (d : Demand l) (hi : S.Fits o i d) :
    ∀ U, profile (S.col i) U = d.edge.target.score U := by
  have h : Column.whole (S.col i) = Column.whole (S.col o) := by rw [S.common, S.common]
  intro U
  rw [calibrated_profile (S.valid o) ho h, hi]

theorem base_square (hs : S.Symmetric) (ho : S.Calibrates o) {c : ℝ}
    (h0 : 0 < c) (h1 : c < 1) {j : J} (hj : j ≠ l) : Square (S.B.piece l c j S.state) := by
  rw [← S.common_piece hs o]
  exact square_sum _ _ fun a _ => S.B.neutral_piece hj h0 h1 (calibration (S.valid o) ho a)

variable [Nontrivial J]

theorem active_piece (ho : S.Calibrates o) (d : Demand l) (hi : S.Fits o i d)
    (c : ℝ) {j : J} (hj : j ≠ l) :
    ∑ a ∈ active (S.col i), S.B.piece l c j (S.op i a S.state) = d.need c j := by
  have he := S.fit_profile ho d hi
  have hv (a : A i) (ha : a ∈ active (S.col i)) :
      S.B.K l (S.op i a S.state) = d.angle • S.op i a S.state :=
    S.B.forced_eigenvalue (fun b => S.op i b S.state) d.edge l d.r d.s d.ne d.head
      d.tail he a ((active_mem (f := S.col i)).mp ha)
  unfold Demand.need
  split
  next h =>
    subst c
    have ht (a : A i) (ha : a ∈ active (S.col i)) :
        S.B.piece l d.angle j (S.op i a S.state) = ray d.angle d.s ((S.col i a).w j) := by
      have hh := S.B.force (fun b => S.op i b S.state) d.edge he a
        ((active_mem (f := S.col i)).mp ha) j
      rw [Probe.piece, S.B.slice_of (hv a ha), hh, d.tail _ hj, coords_smul]
      rfl
    rw [sum_congr rfl ht, ray_sum _ _ _ (fun a => (S.col i a).w j),
      (recover (S.valid i) d.edge.valid d.edge.inner he).2.1]
  next h =>
    refine sum_eq_zero fun a ha => ?_
    rw [Probe.piece, S.B.slice_away (hv a ha) h, map_zero, map_zero, map_zero, coords_zero]

theorem remainder_square (hs : S.Symmetric) (ho : S.Calibrates o)
    (d : Demand l) (hi : S.Fits o i d)
    {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {j : J} (hj : j ≠ l) :
    Square (S.B.piece l c j S.state - d.need c j) := by
  classical
  rw [← S.common_piece hs i, ← S.active_piece ho d hi c hj, ← sum_compl_add_sum (active (S.col i))
    (fun a => S.B.piece l c j (S.op i a S.state)), add_sub_cancel_right]
  exact square_sum _ _ fun a ha => S.B.neutral_piece hj h0 h1
    (mt (active_mem (f := S.col i)).mpr (mem_compl.mp ha))

end Strategy

end CHSH.Centered
