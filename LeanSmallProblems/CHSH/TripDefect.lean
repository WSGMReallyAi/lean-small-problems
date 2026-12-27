module
public import LeanSmallProblems.CHSH.TripMoment
public import LeanSmallProblems.CHSH.TripCoherence

/-! # The orthogonal complement of a weighted directional span -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

variable {P : I → I → ℝ}

def action (μ : I → ℝ) (P : I → I → ℝ) (x : I → H) (i : I) :=
  EV μ fun j => P i j • x j

def innerW (μ : I → ℝ) (x y : I → H) := E μ fun i => ⟪x i, y i⟫

def form (μ : I → ℝ) (P : I → I → ℝ) (x y : I → H) :=
  EE μ fun i j => P i j * ⟪x i, y j⟫

def defect (μ : I → ℝ) (P : I → I → ℝ) (x y : I → H) :=
  innerW μ x y - form μ P x y

theorem form_id (x y : I → H) :
    form μ P x y = innerW μ x (action μ P y) := by
  simp only [form, EE, innerW, action, EV_right, real_inner_smul_right]

theorem left_expand (x y z : I → H) (t : ℝ) :
    defect μ P (fun i => t • x i - y i) z = t * defect μ P x z - defect μ P y z := by
  simp only [defect, form_id, innerW, inner_sub_left, real_inner_smul_left, E_sub, E_l]
  ring

namespace Projection
variable (F : Projection μ P)

include F

theorem swap (x y : I → H) :
    form μ P x y = form μ P y x := by
  unfold form EE
  rw [E_swap]
  exact E_congr fun i => E_congr fun j => by rw [real_inner_comm, F.symm j i]

theorem swapD (x y : I → H) :
    defect μ P x y = defect μ P y x := by
  rw [defect, defect, F.swap]
  exact congrArg (· - form μ P y x) (E_congr fun i => real_inner_comm _ _)

theorem absorb (x y : I → H) :
    form μ P x (action μ P y) = form μ P x y := by
  simp only [form, EE, action, EV_right, real_inner_smul_right, ← E_l]
  apply E_congr
  intro i
  rw [E_swap]
  exact E_congr fun j => by simp only [← mul_assoc, E_r, F.proj]

theorem sq (x : I → H) :
    innerW μ (action μ P x) (action μ P x) = form μ P x x := by
  rw [← form_id, F.swap, F.absorb]

theorem residual_sq (x : I → H) :
    defect μ P x x =
    innerW μ (fun i => x i - action μ P x i) (fun i => x i - action μ P x i) := by
  have e := F.sq x
  rw [form_id] at e
  simp only [defect, form_id, innerW, inner_sub_left, inner_sub_right, E_sub,
    real_inner_comm (x _) (action _ _ _ _)] at e ⊢
  linarith only [e]

theorem bounds (L : Law μ n) (x : I → H) :
    0 ≤ defect μ P x x ∧ defect μ P x x ≤ innerW μ x x := by
  constructor
  · rw [F.residual_sq]
    exact E_nn L fun _ => real_inner_self_nonneg
  · rw [defect, ← F.sq]
    exact sub_le_self _ (E_nn L fun _ => real_inner_self_nonneg)

theorem vanish (L : Law μ n) {x : I → H} (h : defect μ P x x = 0) (y : I → H) :
    defect μ P y x = 0 := by
  rw [F.residual_sq] at h
  rw [defect, form_id, sub_eq_zero]
  apply E_support L
  intro i hi
  have z := E_eq_zero L (fun j => show
    0 ≤ ⟪x j - action μ P x j, x j - action μ P x j⟫ from
      real_inner_self_nonneg) h hi
  exact congrArg (fun r => ⟪y i, r⟫) (sub_eq_zero.mp (inner_self_eq_zero.mp z))

theorem diff (x y : I → H) (t : ℝ) :
    defect μ P (fun i => t • x i - y i) (fun i => t • x i - y i) =
    t ^ 2 * defect μ P x x + defect μ P y y - 2 * t * defect μ P x y := by
  rw [left_expand, F.swapD x, F.swapD y (fun i => t • x i - y i),
    left_expand, left_expand, F.swapD y x]
  ring

theorem cross_le (L : Law μ n) (x y : I → H) (t : ℝ) :
    -(4 * t) * defect μ P x y ≤
    defect μ P (fun i => t • x i - y i) (fun i => t • x i - y i) := by
  rw [F.diff]
  have h := (F.bounds L (fun i => -t • x i - y i)).1
  rw [F.diff] at h
  linarith only [h]

end Projection

namespace Game

omit [Fintype I] in
theorem gram_mul (v : H) (i j : I) :
    ⟪G.A i v, G.A j v⟫ = ⟪n i, n j⟫ * ⟪v, v⟫ := by
  have h := G.pair i j
  have e := congrArg (fun z => ⟪v, z⟫) (h.spin v)
  simp only [inner_add_right, real_inner_smul_right, ← h.ha.symm v (G.A j v),
    ← h.hd.symm v (G.A i v), real_inner_comm (G.A i v) (G.A j v)] at e
  linarith only [e]

theorem vanish (L : Law μ n) (F : SpaceProj μ n P) (v : H) :
    defect μ P (fun i => G.A i v) (fun i => G.A i v) = 0 := by
  have e := F.paired L
  unfold EE at e
  simp only [defect, form, innerW, EE, G.gram_mul, L.unit, one_mul, ← mul_assoc, E_r, e,
    E_const L]
  ring

def crossP (μ : I → ℝ) (P : I → I → ℝ) (w : H) :=
  EE μ (fun i j => P i j * G.mix w i j)

def diagonal (μ : I → ℝ) (w : H) := E μ (fun i => G.mix w i i)

theorem complement (L : Law μ n) (F : SpaceProj μ n P) {t : ℝ} (ht : 0 < t)
    (w ξ : H) :
    G.crossP μ P w - G.diagonal μ w ≤
      E μ (fun i => G.rGap t w ξ i ^ 2) / (4 * t) := by
  let x := fun i => t • G.B i w - G.C i w
  let y := fun i => G.A i ξ
  have e : defect μ P y y = 0 := G.vanish L F ξ
  have eq : defect μ P (G.vecGap t w ξ) (G.vecGap t w ξ) = defect μ P x x := by
    have h := F.diff x y 1
    rw [e, F.toProjection.vanish L e x] at h
    simpa only [one_smul, one_pow, one_mul, mul_zero, add_zero, sub_zero] using! h
  have hi : innerW μ (G.vecGap t w ξ) (G.vecGap t w ξ) ≤
      E μ (fun i => G.rGap t w ξ i ^ 2) := by
    apply E_mono L
    intro i
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.vecGap_bound t w ξ i) 2
  have ub := (F.bounds L (G.vecGap t w ξ)).2.trans hi
  rw [eq] at ub
  have h := (F.cross_le L (fun i => G.B i w) (fun i => G.C i w) t).trans ub
  change - (4 * t) * (G.diagonal μ w - G.crossP μ P w) ≤ _ at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

end Game

end CHSH.Trip.W
