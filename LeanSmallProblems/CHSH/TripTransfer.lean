module
public import LeanSmallProblems.CHSH.TripDefect
public import LeanSmallProblems.CHSH.TripSquares

/-! # Transferring a response between two different distributions -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

variable {ν : I → ℝ} {P : I → I → ℝ}

theorem E_interchange (μ ν : I → ℝ) (T : I → I → ℝ) :
    E μ (fun i => E ν fun j => T i j) = E ν (fun j => E μ fun i => T i j) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem action_flip (F : Projection μ P) (ν : I → ℝ) (x y : I → H) :
    innerW μ x (action ν P y) = innerW ν (action μ P x) y := by
  simp only [innerW, action, EV_left, EV_right, real_inner_smul_left, real_inner_smul_right]
  rw [E_interchange]
  exact E_congr fun i => E_congr fun j => by rw [F.symm]

theorem action_absorb (F : Projection μ P) (ν : I → ℝ) (x : I → H) :
    action μ P (action ν P x) = action ν P x := by
  funext i
  apply ext_inner_left ℝ
  intro w
  simp only [action, EV_right, real_inner_smul_right, ← E_l]
  rw [E_interchange]
  exact E_congr fun j => by simp only [← mul_assoc, E_r, F.proj]

theorem action_bound (F : Projection μ P) (K : Projection ν P) (L : Law ν n) (x : I → H) :
    innerW μ (action ν P x) (action ν P x) ≤ innerW ν x x := by
  rw [action_flip F, action_absorb F]
  have e := (K.bounds L x).1
  rw [defect, form_id] at e
  have eq : innerW ν (action ν P x) x = innerW ν x (action ν P x) :=
    E_congr fun _ => real_inner_comm _ _
  linarith only [e, eq]

def T (n : I → Vec) (i j : I) := 3 * ⟪n i, n j⟫

theorem t_proj (h : Isotropic μ n) : Projection μ (T n) where
  symm i j := by rw [T, T, real_inner_comm]
  proj i j := by
    calc
      _ = 9 * ∑ k, μ k * (⟪n i, n k⟫ * ⟪n k, n j⟫) := by
        rw [E, mul_sum]
        exact sum_congr rfl fun k _ => by unfold T; ring
      _ = _ := by rw [h.polar, T]; ring

namespace Game

theorem reconstructA (L : Law μ n) (h : Isotropic μ n) (w : H) :
    action μ (T n) (fun i => G.A i w) = fun i => G.A i w := by
  have pair (i j) : Spin.Pair (G.A i) (G.A j) (G.B i) (G.C j)
      ((design L h).c * (design L h).T i j) := by
    have he : (design L h).c * (design L h).T i j = ⟪n i, n j⟫ := by
      simp only [design]
      ring
    rw [he]
    exact G.pair i j
  funext i
  simp only [action, EV, smul_smul]
  exact (design L h).reconstruct pair i w

def aggregate (μ : I → ℝ) (B : I → Op H) : Op H := total μ (product G.A B)

theorem agg (μ : I → ℝ) (B : I → Op H) (w : H) :
    G.aggregate μ B w = EV μ (fun i => G.A i (B i w)) := total_apply _

theorem agg_symm (μ : I → ℝ) {D : I → Op H}
    (h : ∀ i, Observable ((G.A i).comp (D i))) (w z : H) :
    ⟪G.aggregate μ D w, z⟫ = ⟪w, G.aggregate μ D z⟫ := by
  rw [agg, agg, EV_left, EV_right]
  exact E_congr fun i => (h i).symm _ _

theorem agg_spin (μ : I → ℝ) (D : I → Op H) (w z : H) :
    innerW μ (fun i => G.A i w) (fun i => D i z) = ⟪w, G.aggregate μ D z⟫ := by
  rw [agg, EV_right]
  exact E_congr fun i => (G.pair i i).ha.symm _ _

end Game

end CHSH.Trip.W
