module
public import LeanSmallProblems.CHSH.TripMeans

/-! # A weighted projection built one coordinate at a time, including zero-mass labels -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

variable {I : Type*} [Fintype I] {μ : I → ℝ} {n : I → Vec} {P : I → I → ℝ}

def applyP (μ : I → ℝ) (P : I → I → ℝ) (x : I → ℝ) (i : I) :=
  E μ fun j => P i j * x j

def Fixes (μ : I → ℝ) (P : I → I → ℝ) (x : I → ℝ) :=
  ∀ i, 0 < μ i → applyP μ P x i = x i

def diagSum (μ : I → ℝ) (P : I → I → ℝ) :=
  E μ fun i => P i i

structure Projection (μ : I → ℝ) (P : I → I → ℝ) : Prop where
  symm : ∀ i j, P i j = P j i
  proj : ∀ i j, E μ (fun k => P i k * P k j) = P i j

namespace Projection
variable (F : Projection μ P)

include F

theorem move (x y : I → ℝ) :
    E μ (fun i => x i * applyP μ P y i) = E μ (fun i => applyP μ P x i * y i) := by
  unfold applyP
  simp only [← E_l, ← E_r]
  rw [E_swap]
  exact E_congr fun i => E_congr fun j => by rw [F.symm j i]; ring

theorem idem (x : I → ℝ) (i : I) :
    applyP μ P (applyP μ P x) i = applyP μ P x i := by
  unfold applyP
  simp only [← E_l]
  rw [E_swap]
  apply E_congr
  intro j
  simp only [← mul_assoc, E_r, F.proj]

theorem residual (x : I → ℝ) (i : I) :
    E μ (fun j => P i j * (x j - applyP μ P x j)) = 0 := by
  simp only [mul_sub, E_sub]
  exact sub_eq_zero.mpr (F.idem x i).symm

theorem inner_residual (x y : I → ℝ) :
    E μ (fun j => (x j - applyP μ P x j) * applyP μ P y j) = 0 := by
  rw [F.move (fun j => x j - applyP μ P x j) y]
  simp only [show ∀ j, applyP μ P (fun i => x i - applyP μ P x i) j = 0
    from F.residual x, zero_mul, E, mul_zero, sum_const_zero]

/-- The next orthogonal direction costs at most one unit of trace.
The functions carried along may be an arbitrary family. -/
theorem extend (L : Law μ n) (x : I → ℝ) :
    ∃ Q, Projection μ Q ∧ Fixes μ Q x ∧ diagSum μ Q ≤ diagSum μ P + 1 ∧
      ∀ y, Fixes μ P y → Fixes μ Q y := by
  let r := fun i => x i - applyP μ P x i
  let a := E μ fun i => r i * r i
  have resid : ∀ i, E μ (fun j => P i j * r j) = 0 := F.residual x
  have apos : 0 ≤ a := E_nn L fun i => mul_self_nonneg _
  rcases apos.eq_or_lt with e|e
  · refine ⟨P, F, ?_, by linarith, fun _ h => h⟩
    intro i hi
    have z := E_eq_zero L (fun j => mul_self_nonneg (r j)) e.symm hi
    exact (sub_eq_zero.mp (mul_self_eq_zero.mp z)).symm
  let Q := fun i j => P i j + (1 / a) * (r i * r j)
  have applyQ (y : I → ℝ) (i : I) :
      applyP μ Q y i = applyP μ P y i + (1 / a) * r i * E μ (fun j => r j * y j) := by
    simp only [Q, applyP, ← E_l, ← E_add]
    exact E_congr fun j => by ring
  have sym (i j) : Q i j = Q j i := by
    unfold Q
    rw [F.symm i j, mul_comm (r i)]
  have rx : E μ (fun j => r j * x j) = a := by
    have eh : E μ (fun j => r j * x j) = a + E μ (fun j => r j * applyP μ P x j) := by
      dsimp only [a, r]
      rw [← E_add]
      exact E_congr fun _ => by ring
    exact eh.trans (by rw [show E μ (fun j => r j * applyP μ P x j) = 0
      from F.inner_residual x x, add_zero])
  refine ⟨Q, ⟨sym, ?_⟩, ?_, ?_, ?_⟩
  · intro i j
    have ep : E μ (fun k => r k * P k j) = 0 := by
      rw [← resid j]
      exact E_congr fun k => by rw [F.symm k j, mul_comm]
    change applyP μ Q (fun k => Q k j) i = Q i j
    rw [applyQ]
    have ep' : applyP μ P (fun k => Q k j) i = P i j := by
      simp only [Q, applyP, mul_add, E_add, F.proj]
      have ex : E μ (fun k => P i k * (1 / a * (r k * r j))) =
          (r j / a) * E μ (fun k => P i k * r k) := by
        rw [← E_l]
        exact E_congr fun k => by ring
      rw [ex, resid, mul_zero, add_zero]
    rw [ep']
    have ex : E μ (fun k => r k * Q k j) = E μ (fun k => r k * P k j) +
        (r j / a) * a := by
      change _ = _ + _ * E μ (fun k => r k * r k)
      rw [← E_l, ← E_add]
      exact E_congr fun k => by dsimp only [Q]; ring
    rw [ex, ep, zero_add, div_mul_cancel₀ _ e.ne']
    dsimp only [Q]
    ring
  · intro i _
    rw [applyQ, rx, mul_right_comm, one_div, inv_mul_cancel₀ e.ne', one_mul]
    dsimp only [r]
    ring
  · simp only [Q, diagSum, E_add, E_l]
    change _ + 1 / a * a ≤ _
    rw [one_div, inv_mul_cancel₀ e.ne']
  intro y h i hi
  have ry : E μ (fun j => r j * y j) = 0 := by
    rw [← F.inner_residual x y]
    exact E_support L fun j hj => by rw [h j hj]
  rw [applyQ, ry, mul_zero, add_zero, h i hi]

end Projection

end CHSH.Trip.W
