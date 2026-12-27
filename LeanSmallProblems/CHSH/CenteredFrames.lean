module
public import LeanSmallProblems.CHSH.CenteredMeasure

/-! # Finite real flagged strategies from a common Gram matrix in each block -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Bundle

/-- A common partner apparatus. A row may rotate the frame but cannot
change its Gram matrix. Hidden refinements may be merged on output. -/
structure Frames (J K A T X R : Type*) [Fintype J] [Fintype K] [Fintype A] [Fintype T] where
  ref : X
  partner : K → Probe J (Space T)
  vec : K → X → Plane A T
  lab : K → X → A → R
  gram : ∀ k x s t, ⟪col (vec k ref) s, col (vec k ref) t⟫ =
    ⟪col (vec k x) s, col (vec k x) t⟫
  unit : ∑ k, ‖vec k ref‖ ^ 2 = 1

namespace Frames
variable {J K A T X R : Type*} [Fintype J] [Fintype K] [Fintype A] [Fintype T]
  (f : Frames J K A T X R)

def U (k : K) (x : X) : Rotation A :=
  (rotate _ _ (f.gram k x)).choose

theorem lift_ref (k : K) (x : X) :
    lift (f.U k x) (f.vec k f.ref) = f.vec k x :=
  col_ext (rotate _ _ (f.gram k x)).choose_spec

variable [Fintype R] [DecidableEq R]

def strategy : Strategy J (Bundle K (Plane A T)) X (fun _ => R) where
  B := direct fun k => direct fun _ => f.partner k
  state := WithLp.toLp 2 fun k => f.vec k f.ref
  unit := (norm_sq _).trans f.unit
  op x r := act fun k => measure (f.lab k x) (f.U k x) r
  complete x v w := by
    simp only [PiLp.inner_apply (act _ _) (act _ _), act_apply]
    rw [sum_comm, PiLp.inner_apply v w]
    exact sum_congr rfl fun k _ => measure_sum _ _ _ _
  commP x r v := PiLp.ext fun k =>
    measure_comm (f.lab k x) (f.U k x) r (f.partner k).P (v k)
  commQ x r j v := PiLp.ext fun k =>
    measure_comm (f.lab k x) (f.U k x) r ((f.partner k).Q j) (v k)

theorem symmetric : f.strategy.Symmetric :=
  fun x r => symm _ fun k => measure_symm (f.lab k x) (f.U k x) r

theorem projective (x : X) (r : R) (v : Bundle K (Plane A T)) :
    f.strategy.op x r (f.strategy.op x r v) = f.strategy.op x r v :=
  PiLp.ext fun k => measure_idem (f.lab k x) (f.U k x) r (v k)

omit [Fintype R] in
def data (x : X) (r : R) : Column J :=
  Column.whole fun k => Column.whole fun a =>
    if f.lab k x a = r then (f.partner k).read (f.vec k x a) else Column.zero J

theorem observed (x : X) (r : R) : f.strategy.col x r = f.data x r := by
  unfold Strategy.col strategy data
  dsimp only
  rw [direct_read]
  congr 1
  funext k
  rw [act_apply, read_measure]
  simp only [lift_ref]

end Frames

theorem identity_label {J A : Type*} [Fintype A] [DecidableEq A] (r : A)
    (v : A → Column J) :
    Column.whole (fun a => if a = r then v a else Column.zero J) = v r := by
  ext <;> simp only [Column.whole] <;> rw [sum_eq_single r] <;>
    first | (intro a _ h; simp [h, Column.zero]) | simp

end CHSH.Centered
