module
public import LeanSmallProblems.CHSH.TripKernel

/-! # Projecting the directional Gram matrix and measuring its squared defect -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
variable {I : Type*} [Fintype I] {μ : I → ℝ} {n : I → Vec} {P : I → I → ℝ}

/-- The scalar version of the squared Hilbert--Schmidt error of the second
moment from isotropy, normalized to be zero for every isotropic frame. -/
def hSq (μ : I → ℝ) (n : I → Vec) := 9 * EE μ (fun i j => ⟪n i, n j⟫ ^ 2) - 3

def remainder (n : I → Vec) (P : I → I → ℝ) (i j : I) :=
  3 * ⟪n i, n j⟫ - P i j

structure SpaceProj (μ : I → ℝ) (n : I → Vec) (P : I → I → ℝ)
    : Prop extends Projection μ P where
  trace : diagSum μ P ≤ 3
  fixes : ∀ i j, 0 < μ i → E μ (fun k => P i k * ⟪n k, n j⟫) = ⟪n i, n j⟫

theorem project (L : Law μ n) : ∃ P, SpaceProj μ n P := by
  let O := fun (_ _ : I) => (0:ℝ)
  have z : Projection μ O := ⟨fun _ _ => rfl, fun i j => by simp [O, E]⟩
  have tr : diagSum μ O = 0 := by simp [diagSum, O, E]
  obtain ⟨P₁, R₁, hx, u, _⟩ := z.extend L (fun i => X (n i))
  obtain ⟨P₂, R₂, hy, v, l⟩ := R₁.extend L (fun i => Y (n i))
  obtain ⟨P₃, R₃, hz, w, m⟩ := R₂.extend L (fun i => Z (n i))
  refine ⟨P₃, R₃, by linarith only [tr, u, v, w], ?_⟩
  intro i j hi
  have a := m _ (l _ hx) i hi
  have b := m _ hy i hi
  have c := hz i hi
  unfold applyP at a b c
  simp only [dot_vec, mul_add, ← mul_assoc, E_add, E_r, a, b, c]

namespace SpaceProj

theorem paired (F : SpaceProj μ n P) (L : Law μ n) :
    EE μ (fun i j => P i j * ⟪n i, n j⟫) = 1 := by
  unfold EE
  rw [← E_const L 1]
  apply E_support L
  intro i hi
  exact (E_congr fun j => by rw [real_inner_comm (n i) (n j)] :
    E μ (fun j => P i j * ⟪n i, n j⟫) =
      E μ (fun j => P i j * ⟪n j, n i⟫)).trans ((F.fixes i i hi).trans (L.unit i))

theorem norm_id (F : SpaceProj μ n P) : EE μ (fun i j => P i j ^ 2) = diagSum μ P := by
  unfold EE diagSum
  apply E_congr
  intro i
  exact (E_congr fun j => by rw [sq, ← F.symm i j] :
    E μ (fun j => P i j ^ 2) = E μ (fun j => P i j * P j i)).trans (F.proj i i)

theorem cost (F : SpaceProj μ n P) (L : Law μ n) :
    EE μ (fun i j => remainder n P i j ^ 2) ≤ hSq μ n := by
  have h : EE μ (fun i j => remainder n P i j ^ 2) =
      9 * EE μ (fun i j => ⟪n i, n j⟫ ^ 2) -
      6 * EE μ (fun i j => P i j * ⟪n i, n j⟫) + EE μ (fun i j => P i j ^ 2) := by
    simp only [EE, ← E_l, ← E_add, ← E_sub, remainder]
    exact E_congr fun i => E_congr fun j => by ring
  rw [h, F.paired L, F.norm_id, hSq]
  linarith only [F.trace]

theorem fee (F : SpaceProj μ n P) (L : Law μ n) :
    EE μ (fun i j => remainder n P i j * ⟪n i, n j⟫) = hSq μ n / 3 := by
  have h : EE μ (fun i j => remainder n P i j * ⟪n i, n j⟫) =
      3 * EE μ (fun i j => ⟪n i, n j⟫ ^ 2) - EE μ (fun i j => P i j * ⟪n i, n j⟫) := by
    simp only [EE, ← E_l, ← E_sub, remainder]
    exact E_congr fun i => E_congr fun j => by ring
  rw [h, F.paired L, hSq]
  ring

end SpaceProj

theorem hSq_nn (L : Law μ n) : 0 ≤ hSq μ n := by
  obtain ⟨_, F⟩ := project L
  exact le_trans (E_nn L fun i => E_nn L fun j => sq_nonneg _) (F.cost L)

end CHSH.Trip.W
