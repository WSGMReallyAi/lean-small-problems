module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-! # Positive quadratic forms shared by every neighbourhood through a given letter -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Incidence

abbrev Form (J : Type*) := QuadraticForm ℝ (J → ℝ)
abbrev Seed (J : Type*) := Unit ⊕ J ⊕ (J × J)

variable {J : Type*}

def rankOne (f : (J → ℝ) →ₗ[ℝ] ℝ) : Form J := QuadraticMap.linMulLin f f

@[simp] theorem rankOne_apply (f : (J → ℝ) →ₗ[ℝ] ℝ) (z : J → ℝ) :
    rankOne f z = (f z) ^ 2 := by simp [rankOne, sq]

def coord (j : J) : (J → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j

@[simp] theorem coord_apply (j : J) (z : J → ℝ) : coord j z = z j := rfl

def energy (G : Finset J) : Form J :=
  ∑ u ∈ G, ∑ v ∈ G, rankOne (coord u - coord v)

theorem energy_apply (G : Finset J) (z : J → ℝ) :
    energy G z = ∑ u ∈ G, ∑ v ∈ G, (z u - z v) ^ 2 := by
  simp [energy, sum_apply]

theorem energy_nonneg (G : Finset J) (z : J → ℝ) : 0 ≤ energy G z := by
  rw [energy_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The same positive form is used in *all* rows with this neighbourhood. -/
def block (e : ℝ) (G : Finset J) : Form J :=
  (G.card : ℝ)⁻¹ • ((∑ l ∈ G, rankOne (coord l)) + (e⁻¹ - 1) • energy G)

theorem block_apply (e : ℝ) (G : Finset J) (z : J → ℝ) :
    block e G z = (G.card : ℝ)⁻¹ *
      ((∑ l ∈ G, (z l) ^ 2) + (e⁻¹ - 1) * energy G z) := by
  simp only [block, sum_apply, smul_apply, smul_eq_mul, add_apply, rankOne_apply, coord_apply]

theorem block_nonneg {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (G : Finset J) (z : J → ℝ) :
    0 ≤ block e G z := by
  rw [block_apply]
  have hd : 0 ≤ e⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ he).mpr he')
  exact mul_nonneg (by positivity) <| add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg hd (energy_nonneg _ _))

def atom (e : ℝ) (j : J) : Seed J → Form J
  | .inl _ => (1 - e) • rankOne (coord j)
  | .inr (.inl l) => e • rankOne (coord j + e⁻¹ • (coord l - coord j))
  | .inr (.inr (u, v)) => (e⁻¹ - 1) • rankOne (coord u - coord v)

theorem atom_nonneg {e : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (j : J) (h : Seed J) (z : J → ℝ) : 0 ≤ atom e j h z := by
  have hd : 0 ≤ e⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ he).mpr he')
  rcases h with h | l | ⟨u, v⟩ <;> simp only [atom, smul_apply, smul_eq_mul, rankOne_apply]
  · exact mul_nonneg (sub_nonneg.mpr he') (sq_nonneg _)
  · exact mul_nonneg he.le (sq_nonneg _)
  · exact mul_nonneg hd (sq_nonneg _)

theorem atom_identity {e : ℝ} (he : 0 < e) (x y : ℝ) :
    (1 - e) * x ^ 2 + e * (x + e⁻¹ * (y - x)) ^ 2 =
    y ^ 2 + (e⁻¹ - 1) * (x - y) ^ 2 := by field_simp; ring

variable [DecidableEq J]

def coef (j : J) (G : Finset J) : Seed J → ℝ
  | .inl _ => 1
  | .inr (.inl l) => if l ∈ G then (G.card : ℝ)⁻¹ else 0
  | .inr (.inr (u, v)) =>
      if u ∈ G.erase j then (if v ∈ G then (G.card : ℝ)⁻¹ else 0) else 0

theorem coef_bounds {j : J} {G : Finset J} (hj : j ∈ G) (h : Seed J) :
    0 ≤ coef j G h ∧ coef j G h ≤ 1 := by
  have hk : (1 : ℝ) ≤ G.card := by exact_mod_cast card_pos.mpr ⟨j, hj⟩
  have hk' : (G.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  rcases h with h | l | ⟨u, v⟩ <;> simp only [coef] <;> (try split_ifs) <;>
    constructor <;> first | exact hk' | positivity | exact le_rfl

variable [Fintype J]

omit [Fintype J] in
theorem split_energy {j : J} {G : Finset J} (hj : j ∈ G) (z : J → ℝ) :
    energy G z = (∑ v ∈ G, (z j - z v) ^ 2) +
      ∑ u ∈ G.erase j, ∑ v ∈ G, (z u - z v) ^ 2 := by
  rw [energy_apply, ← add_sum_erase _ _ hj]

theorem filter_seed (j : J) (G : Finset J) (e : ℝ) (z : J → ℝ) :
    (∑ h, coef j G h * atom e j h z) =
      (1 - e) * z j ^ 2 +
      ((G.card : ℝ)⁻¹ * (∑ l ∈ G, e * (z j + e⁻¹ * (z l - z j)) ^ 2) +
        (G.card : ℝ)⁻¹ * ((e⁻¹ - 1) * (∑ u ∈ G.erase j, ∑ v ∈ G, (z u - z v) ^ 2))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, coef,
    atom, smul_apply, smul_eq_mul, rankOne_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, coord_apply, one_mul, ite_mul, zero_mul]
  simp only [sum_ite_mem, univ_inter, ← ite_sum_zero, ← mul_sum]

theorem decompose {e : ℝ} (he : 0 < e) {j : J} {G : Finset J} (hj : j ∈ G)
    (z : J → ℝ) : ∑ h, coef j G h * atom e j h z = block e G z := by
  have hk : (G.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨j, hj⟩).ne'
  have hs := sum_congr (s₁ := G) (s₂ := G) rfl
    (fun l _ => atom_identity he (z j) (z l))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  rw [filter_seed, block_apply, split_energy hj]
  simp only [← mul_sum]
  linear_combination (G.card : ℝ)⁻¹ * hs - ((1 - e) * z j ^ 2) * inv_mul_cancel₀ hk

omit [DecidableEq J] in
theorem frame_apply (e : ℝ) (j : J) (z : J → ℝ) :
    (∑ h, atom e j h z) =
      (1 - e) * z j ^ 2 + ((∑ l, e * (z j + e⁻¹ * (z l - z j)) ^ 2) +
        (e⁻¹ - 1) * energy univ z) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, atom,
    smul_apply, smul_eq_mul, rankOne_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, coord_apply, energy_apply, mul_sum]

end CHSH.Incidence
