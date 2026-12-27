module
public import LeanSmallProblems.CHSH.TripTwoTests
public import LeanSmallProblems.CHSH.Tight

/-! # Recovering the mixed-moment budget from a tight frame projection -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum Tight

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {A B C : I → Op H} (f : Design I)

/-- Neither of the two input lists has to lie in the frame range. -/
theorem projection (ha : ∀ i, Observable (A i)) (recA : f.Reconstruct A)
    (dim : f.c ≤ 1 / 3) (u v : I → H)
    (cross : ∀ i j, ⟪A i (u i), A j (v j)⟫ = f.c * f.T i j * ⟪u i, v j⟫) :
    ⟪f.avg A u, f.avg A u⟫ + ⟪f.avg A v, f.avg A v⟫ +
      4 * ⟪f.avg A u, f.avg A v⟫ ≤ f.mass u + f.mass v := by
  rcases le_or_gt ⟪f.avg A u, f.avg A v⟫ 0 with hc|hc
  · linarith only [hc, f.lower ha recA u, f.lower ha recA v, f.upper u, f.upper v]
  have hp := f.polar u v cross
  have hdiff : 12 * ⟪f.avg A u, f.avg A v⟫ ≤ f.energy (u + v) - f.energy (u - v) := by
    rcases le_total 0 (f.energy (u + v) - f.energy (u - v)) with h|h
    · linarith only [hp, mul_le_mul_of_nonneg_right dim h]
    linarith only [hc, hp, mul_nonpos_of_nonneg_of_nonpos f.range.1 h]
  have hd := f.lower ha recA (u - v)
  have eq : f.avg A (u - v) = f.avg A u - f.avg A v := by
    simp [Design.avg, map_sub, smul_sub, sum_sub_distrib]
  rw [eq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (f.avg A u) (f.avg A v)] at hd
  have hm : f.mass (u + v) + f.mass (u - v) = 2 * (f.mass u + f.mass v) := by
    unfold Design.mass
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    ring
  linarith only [hd, hdiff, hm, f.upper (u + v), f.upper (u - v)]

theorem mass_scaled (hB : ∀ i, Observable (B i)) (w : H) (hw : ⟪w, w⟫ = 1) (t : ℝ) :
    f.mass (fun i => t • B i w) ≤ t ^ 2 := by
  unfold Design.mass
  calc
    _ ≤ ∑ i, f.μ i * t ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc t, ← sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (sq_nonneg _) ((hB i).bound w |>.trans_eq hw)) (f.pos i)
    _ = _ := by rw [← sum_mul, f.total, one_mul]

def frameWeight (i : I) := 3 * f.μ i

theorem frame_weights : Weights (frameWeight f) where
  nonneg i := mul_nonneg (by norm_num) (f.pos i)
  mass := by unfold frameWeight; rw [← mul_sum, f.total, mul_one]

def product (A B : I → Op H) (i : I) : Op H := (A i).comp (B i)

theorem frame_total (w : H) :
    total (frameWeight f) (product A B) w =
      (3:ℝ) • f.avg A (fun i => B i w) := by
  simp only [total_apply, frameWeight, product, LinearMap.comp_apply, Design.avg,
    Finset.smul_sum, smul_smul]

theorem frame_budget
    (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j))
    (dim : f.c ≤ 1 / 3) :
    Budget (frameWeight f) (product A B) (product A C) 0 := by
  intro w hw t _
  let u := fun i => t • B i w
  let v := fun i => C i w
  have cr (i j) : ⟪A i (u i), A j (v j)⟫ = f.c * f.T i j * ⟪u i, v j⟫ := by
    simp only [u, v, map_smul, real_inner_smul_left, (pair i j).cross]
    ring
  have hp := projection f (fun i => (pair i i).ha) (f.reconstruct pair) dim u v cr
  have hu : f.mass u ≤ t ^ 2 := mass_scaled f (fun i => (pair i i).hb) w hw t
  have hv : f.mass v ≤ 1 := by
    simpa [v] using mass_scaled f (fun i => (pair i i).hc) w hw 1
  have eq : f.avg A u = t • f.avg A (fun i => B i w) := by
    simp only [u, Design.avg, map_smul, Finset.smul_sum, smul_comm t]
  rw [eq] at hp
  simp only [frame_total, v, real_inner_smul_left, real_inner_smul_right] at hp ⊢
  linarith only [hp, hu, hv]

theorem frame_score (w : H) :
    ⟪w, total (frameWeight f) (product A B) w⟫ = 3 * f.score A B w := by
  simp only [total_score, frameWeight, product, LinearMap.comp_apply, Design.score,
    mul_sum, mul_assoc]

theorem frame_certificate
    (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j))
    (dim : f.c ≤ 1 / 3) :
    Certificate (errors (frameWeight f) (product A B))
      (errors (frameWeight f) (product A C)) 0 := by
  have p := fun i => pair i i
  refine budget_certificate (frame_weights f)
    (fun i => Tight.product (p i).ha (p i).hb (p i).ab)
    (fun i => Tight.product (p i).ha (p i).hc (p i).ac) ?_ le_rfl
    (frame_budget f pair dim)
  intro i z
  simp only [product, LinearMap.comp_apply]
  rw [← (p i).ab (C i z), ← (p i).ac (B i z), (p i).bc z]

theorem floor_zero : floorAt 0 = 3 / 2 := by
  have hl := floor_linear (δ := 0) le_rfl
  have hu := floor_le (δ := 0) le_rfl
  linarith

/-- The curved bound applies to any common tight frame with c ≤ 1/3,
regardless of the number of nonorthogonal directions or ambient dimension. -/
theorem frame_bound
    (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j))
    (dim : f.c ≤ 1 / 3) (w : H) (hw : ⟪w, w⟫ = 1) :
    3 / 2 ≤ loss ((3 - 3 * f.score A B w) / 2) ((3 - 3 * f.score A C w) / 2) := by
  have e := (frame_certificate f pair dim).result w hw
  rwa [errors_score (frame_weights f) hw, errors_score (frame_weights f) hw,
    frame_score, frame_score, floor_zero] at e

end CHSH.Trip
