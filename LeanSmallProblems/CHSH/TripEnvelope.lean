module
public import LeanSmallProblems.CHSH.TripShift

/-! # The uniform shifted boundary from a family of mixed-moment tests -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {M N : Op H} {h e : ℝ}

structure Envelope (M N : Op H) (h : ℝ) : Prop where
  left : Bounded M
  right : Bounded N
  pos : 0 ≤ h
  test : ∀ t, 0 < t → ∀ w : H, ⟪w, w⟫ = 1 →
    ⟪add M N (a t) (b t) w, add M N (t ^ 2 * b t) (a t) w⟫ ≤
    bound t (fee t h) ⟪w, M w⟫ ⟪w, N w⟫

namespace Envelope
variable (D : Envelope M N h)
include D

theorem boundary {x y : ℝ} (he : 9 * h < e) (mem : (x, y) ∈ closure (joint M N))
    (hmin : ∀ p ∈ closure (joint M N),
      loss (x + e) (y + e) ≤ loss (p.1 + e) (p.2 + e)) :
    3 / 2 ≤ loss (x + e) (y + e) := by
  have hmem := box D.left D.right mem
  have hx : 0 ≤ x := hmem.1.1
  have hy : 0 ≤ y := hmem.1.2
  have ep : 0 < e := lt_of_le_of_lt (mul_nonneg (by norm_num) D.pos) he
  let t := Real.sqrt ((y + e) / (x + e))
  have ht : 0 < t := by dsimp [t]; positivity
  have heq : y + e = t ^ 2 * (x + e) := by
    dsimp only [t]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have ha : 0 ≤ a t := by unfold a; positivity
  have hb : 0 ≤ b t := by unfold b; positivity
  have hl : 0 ≤ a t * x + b t * y := by positivity
  have low (p : ℝ × ℝ) (hp : p ∈ closure (joint M N)) :
      a t * x + b t * y ≤ a t * p.1 + b t * p.2 := by
    have hp' := (box D.left D.right hp).1
    have ps : 2 * t * loss (x + e) (y + e) = a t * (x + e) + b t * (y + e) := by
      rw [heq]
      exact price_eq (by positivity) ht
    have u := le_trans (mul_le_mul_of_nonneg_left (hmin p hp) (by positivity : 0 ≤ 2 * t))
      (Trip.price (add_nonneg hp'.1 ep.le) (add_nonneg hp'.2 ep.le))
    linarith only [ps, u]
  have htan := tangent D.left D.right ha hb hl mem rfl low (t ^ 2 * b t) (a t)
    (fun p => bound t (fee t h) p.1 p.2) (by unfold bound; fun_prop) (D.test t ht)
  rw [heq]
  apply shifted_contact ht (by positivity) ep.le he.le
  rw [add_sub_cancel_right, ← heq, add_sub_cancel_right]
  exact sub_nonpos.mpr htan

/-- This applies even at h = 0 and when the infimum of a score is not attained. -/
theorem result (v : H) (hv : ⟪v, v⟫ = 1) :
    3 / 2 ≤ loss (⟪v, M v⟫ + 9 * h) (⟪v, N v⟫ + 9 * h) := by
  have p : (⟪v, M v⟫, ⟪v, N v⟫) ∈ closure (joint M N) := subset_closure ⟨v, hv, rfl⟩
  let s := {e : ℝ | 3 / 2 ≤ loss (⟪v, M v⟫ + e) (⟪v, N v⟫ + e)}
  have hs : Ioi (9 * h) ⊆ s := by
    intro e he
    obtain ⟨⟨x, y⟩, mem, hmin⟩ := (compact D.left D.right).exists_isMinOn
      ⟨_, p⟩ (f := fun q => loss (q.1 + e) (q.2 + e)) (by unfold loss; fun_prop)
    exact le_trans (D.boundary he mem (fun q hq => hmin hq)) (hmin p)
  have hc : IsClosed s := isClosed_le continuous_const (by unfold loss; fun_prop)
  exact closure_minimal hs hc (by rw [closure_Ioi]; exact le_rfl : 9 * h ∈ closure (Ioi (9 * h)))

end Envelope

variable {I : Type*} [Fintype I] {μ : I → ℝ} {n : I → Vec} (G : Game H n)

theorem Game.envelope (L : Law μ n) : Envelope (G.M μ) (G.N μ) (hSq μ n) :=
  ⟨G.boundedM L, G.boundedN L, hSq_nn L, fun _ ht _ hw => G.mixed L ht hw⟩

theorem Game.value_loss (L : Law μ n) (p : ℝ) :
    G.value μ p =
      1 - (p * ⟪G.state, G.M μ G.state⟫ + (1 - p) * ⟪G.state, G.N μ G.state⟫) / 3 := by
  simp only [value, G.applyM L, G.applyN L, real_inner_smul_right, inner_sub_right, G.unit,
    response, EV_right, E]
  ring

/-- A bound uniform in the number of directions and both receiver priors.
Only cross-receiver commutation and the Gram anticommutators are used. -/
theorem Game.stability (L : Law μ n) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    G.value μ p ≤ optimum p + 3 * hSq μ n := by
  have C := G.envelope L
  have h := C.result G.state G.unit
  have he := mul_nonneg (by norm_num : 0 ≤ (9:ℝ)) C.pos
  have s := le_trans (mul_le_mul_of_nonneg_left h (slope hp hq).1)
    (supporting hp hq (add_nonneg (C.left.nonneg G.state) he)
      (add_nonneg (C.right.nonneg G.state) he))
  rw [G.value_loss L, optimum, rad_eq]
  unfold priceSlope at s
  linarith only [s]

end CHSH.Trip.W
