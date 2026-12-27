module
public import LeanSmallProblems.CHSH.TripPrice

/-! # The operator block retains both orders of multiplication -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.Block

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X Y : Op H} {t : ℝ}

def c (t : ℝ) := (t + 1) ^ 2
def f (t : ℝ) := t ^ 2 + 3 * t + 1

/-- The quadratic form after eliminating the common spin column. -/
def Q (X Y : Op H) (u v : H) :=
  ⟪u, u⟫ + ⟪v, v⟫ - ⟪X u, X u⟫ - ⟪Y v, Y v⟫+
    ⟪X u, Y v⟫ + 3 * ⟪Y u, X v⟫

/-- Its polarization. Neither of the mixed terms is symmetrized in the
operators. Only the two pairs of test vectors are interchangeable. -/
def D (X Y : Op H) (u v w z : H) :=
  ⟪u, w⟫ + ⟪v, z⟫ - ⟪X u, X w⟫ - ⟪Y v, Y z⟫+
    (⟪X u, Y z⟫ + ⟪X w, Y v⟫ + 3 * ⟪Y u, X z⟫ + 3 * ⟪Y w, X v⟫) / 2

structure Law (X Y : Op H) : Prop where
  left : ∀ w z, ⟪X w, z⟫ = ⟪w, X z⟫
  right : ∀ w z, ⟪Y w, z⟫ = ⟪w, Y z⟫
  gram : ∀ u v, 0 ≤ Q X Y u v

theorem shift (X Y : Op H) (u v w z : H) (s r : ℝ) :
    Q X Y (s • u + r • w) (s • v + r • z) =
      s ^ 2 * Q X Y u v + 2 * s * r * D X Y u v w z + r ^ 2 * Q X Y w z := by
  simp only [Q, D, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_right, real_inner_comm]
  ring

def energy (X Y : Op H) (t : ℝ) (u v w z : H) :=
  a t * c t * Q X Y u 0 + b t * c t * Q X Y 0 v
  - 4 * t * a t * D X Y u 0 w z + 4 * b t * D X Y 0 v w z
  + 4 * (t + 2) * b t * Q X Y w z

theorem energy_bound (h : Law X Y) (ht : 0 < t) (u v w z : H) :
    4 * f t * (t ^ 2 + 4 * t + 1) * Q X Y w z ≤ c t * energy X Y t u v w z := by
  have ha : 0 ≤ a t := by unfold a; positivity
  have hb : 0 ≤ b t := by unfold b; positivity
  have e := mul_nonneg ha (h.gram (c t • u + ( - 2 * t) • w) (c t • 0 + ( - 2 * t) • z))
  have d := mul_nonneg hb (h.gram (c t • 0 + (2:ℝ) • w) (c t • v + (2:ℝ) • z))
  rw [shift] at e d
  unfold energy f
  simp only [c, a, b] at e d ⊢
  linarith only [e, d]

def charge (t : ℝ) (p q k : H) :=
  a t * c t * ⟪p, p⟫ + b t * c t * ⟪q, q⟫ +
  2 * (t - 1) * ⟪q - t • p, k⟫ + 4 * ⟪k, k⟫

theorem scalar_charge {x r : ℝ} (h : x ^ 2 ≤ r) (p k : H) :
    r / 2 * ⟪p, p⟫ + 2 * x * ⟪p, k⟫ + 2 * ⟪k, k⟫ ≥ 0 := by
  have e : 0 ≤ ⟪x • p + (2:ℝ) • k, x • p + (2:ℝ) • k⟫ := real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p k] at e
  linarith only [e, mul_le_mul_of_nonneg_right h
    (show 0 ≤ ⟪p, p⟫ from real_inner_self_nonneg)]

theorem charge_bound (ht : 0 < t) (p q k : H) :
    a t * c t / 2 * ⟪p, p⟫ + b t * c t / 2 * ⟪q, q⟫ ≤ charge t p q k := by
  have hp : ( - (t - 1) * t) ^ 2 ≤ a t * c t := by
    unfold a c
    linarith only [show 0 ≤ 6 * t ^ 3 + 4 * t ^ 2 + 2 * t by positivity]
  have hq : (t - 1) ^ 2 ≤ b t * c t := by
    unfold b c
    linarith only [show 0 ≤ 2 * t ^ 3 + 4 * t ^ 2 + 6 * t by positivity]
  rw [charge, inner_sub_left, real_inner_smul_left]
  linarith only [scalar_charge hp p k, scalar_charge hq q k]

end CHSH.Trip.Block
