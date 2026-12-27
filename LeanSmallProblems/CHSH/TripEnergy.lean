module
public import LeanSmallProblems.CHSH.TripDefect

/-! # From pointwise coherence to an averaged projection error -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

/-- The scale left over after the mixed-moment cancellation. -/
def rate (t : ℝ) := (t + 1) ^ 2 / t

theorem rate_four {t : ℝ} (ht : 0 < t) : 4 ≤ rate t := by
  rw [rate, le_div_iff₀ ht]
  linarith only [sq_nonneg (t - 1)]

theorem young_one {t : ℝ} (ht : 0 < t) (a v d : ℝ) :
    a * (v + (t + 1) / t * d) ≤ v ^ 2 / 24 + 5 * d ^ 2 / (24 * t) + 35 / 12 * rate t * a ^ 2 := by
  have p : a * v ≤ v ^ 2 / 24 + 6 * a ^ 2 := by linarith only [sq_nonneg (v - 12 * a)]
  have q : a * ((t + 1) / t * d) ≤ 5 * d ^ 2 / (24 * t) + 6 / 5 * rate t * a ^ 2 := by
    unfold rate
    field_simp
    linarith only [sq_nonneg (5 * d - 12 * (t + 1) * a)]
  have h := mul_le_mul_of_nonneg_right (rate_four ht) (sq_nonneg a)
  linarith only [p, q, h, sq_nonneg a]

theorem young_pair {t : ℝ} (ht : 0 < t) (a : ℝ) {x v w d e : ℝ}
    (b : |x| ≤ v + w + (t + 1) / t * (d + e)) :
    a * x ≤ (v ^ 2 + w ^ 2) / 24 + 5 / (24 * t) * (d ^ 2 + e ^ 2) + 35 / 6 * rate t * a ^ 2 := by
  have h : a * x ≤ |a| * (v + w + (t + 1) / t * (d + e)) :=
      (le_abs_self (a * x)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg a))
  have p := young_one ht |a| v d
  have q := young_one ht |a| w e
  rw [sq_abs] at p q
  apply le_trans h
  field_simp at p q ⊢
  linarith only [p, q]

namespace Game
variable {P : I → I → ℝ}

def jointSq (μ : I → ℝ) (w : H) := E μ fun i => ‖G.both w i‖^2
def gapSq (μ : I → ℝ) (t : ℝ) (w ξ : H) := E μ fun i => G.rGap t w ξ i ^ 2

def gramScore (μ : I → ℝ) (w : H) :=
  EE μ fun i j => ⟪n i, n j⟫ * G.mix w i j

theorem symm_sum (F : SpaceProj μ n P) (w : H) :
    EE μ (fun i j => remainder n P i j * G.kernel w i j) =
      3 * G.gramScore μ w - G.crossP μ P w := by
  have eq : EE μ (fun i j => remainder n P i j * G.mix w j i) =
      EE μ (fun i j => remainder n P i j * G.mix w i j) := by
    unfold EE
    rw [E_swap]
    exact E_congr fun i => E_congr fun j => by
      unfold remainder
      rw [real_inner_comm (n i), F.symm j i]
  have e : EE μ (fun i j => remainder n P i j * G.kernel w i j) =
      (EE μ (fun i j => remainder n P i j * G.mix w i j) +
      EE μ (fun i j => remainder n P i j * G.mix w j i)) / 2 := by
    simp only [EE, ← E_div, ← E_add, kernel]
    exact E_congr fun _ => E_congr fun _ => by ring
  rw [e, eq, add_self_div_two]
  simp only [gramScore, crossP, EE, ← E_l, ← E_sub, remainder]
  exact E_congr fun _ => E_congr fun _ => by ring

theorem rho_le {t : ℝ} (ht : 0 < t) (ξ : H) : rho t ξ ≤ rate t / 2 := by
  unfold rho rate
  field_simp
  linarith only [ht, show 0 ≤ ⟪ξ, ξ⟫ from real_inner_self_nonneg]

theorem price (L : Law μ n) (F : SpaceProj μ n P) {t : ℝ} (ht : 0 < t)
    {w ξ : H} (hw : ⟪w, w⟫ = 1) (hξ : ‖ξ‖ ≤ t + 1) :
    3 * G.gramScore μ w - G.crossP μ P w ≤
      G.jointSq μ w / 12 + 5 / (12 * t) * G.gapSq μ t w ξ + 6 * rate t * hSq μ n := by
  let g := G.rGap t w ξ
  let f := fun i => ‖G.both w i‖
  let R := remainder n P
  let T := fun i j => R i j * (G.kernel w i j - rho t ξ * ⟪n i, n j⟫)
  let U := fun i j =>
    (f i ^ 2 + f j ^ 2) / 24 + 5 / (24 * t) * (g i ^ 2 + g j ^ 2) + 35 / 6 * rate t * R i j ^ 2
  have bound : EE μ T ≤ EE μ U :=
    EE_mono L fun i j => young_pair ht _ (G.near L ht hw hξ i j)
  have et : EE μ T = 3 * G.gramScore μ w - G.crossP μ P w - rho t ξ * (hSq μ n / 3) := by
    rw [← G.symm_sum F w, ← F.fee L]
    simp only [EE, ← E_l, ← E_sub, T, R]
    exact E_congr fun _ => E_congr fun _ => by ring
  have eu : EE μ U = G.jointSq μ w / 12 + 5 / (12 * t) * G.gapSq μ t w ξ +
      35 / 6 * rate t * EE μ (fun i j => R i j ^ 2) := by
    simp only [EE, U, E_add, E_div, E_l, E_const L, f, g, gapSq, jointSq]
    ring
  rw [et, eu] at bound
  have hr : 0 ≤ 35 / 6 * rate t := by unfold rate; positivity
  have q := mul_le_mul_of_nonneg_left (F.cost L) hr
  have h := mul_le_mul_of_nonneg_right (rho_le ht ξ) (hSq_nn L)
  dsimp only [R] at bound
  linarith only [bound, q, h]

theorem energy (L : Law μ n) {t : ℝ} (ht : 0 < t)
    {w ξ : H} (hw : ⟪w, w⟫ = 1) (hξ : ‖ξ‖ ≤ t + 1) :
    3 * G.gramScore μ w - G.diagonal μ w ≤
      G.jointSq μ w / 12 + 2 / (3 * t) * G.gapSq μ t w ξ + 6 * rate t * hSq μ n := by
  obtain ⟨P, F⟩ := project L
  have q := G.complement L F ht w ξ
  have h := G.price L F ht hw hξ
  unfold gapSq at h ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at q h ⊢
  linarith only [q, h]

end Game

end CHSH.Trip.W
