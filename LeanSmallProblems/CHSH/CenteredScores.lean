module
public import LeanSmallProblems.CHSH.IncidenceAtoms
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Signed columns, finite second-order cone certificates and the centered cut functions -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

/-- One answer. The ordered product coordinates are auxiliary signed numbers. -/
@[ext] structure Column (J : Type*) where
  u : ℝ
  w : J → ℝ
  z : J → ℝ

namespace Column

variable {J I : Type*}

def add (A B : Column J) : Column J :=
  ⟨A.u + B.u, fun j => A.w j + B.w j, fun j => A.z j + B.z j⟩

def zero (J : Type*) : Column J := ⟨0, fun _ => 0, fun _ => 0⟩

def scale (A : Column J) (t : ℝ) : Column J :=
  ⟨t * A.u, fun j => t * A.w j, fun j => t * A.z j⟩

def whole [Fintype I] (A : I → Column J) : Column J :=
  ⟨∑ i, (A i).u, fun j => ∑ i, (A i).w j, fun j => ∑ i, (A i).z j⟩

variable [Fintype J]

def mass (A : Column J) : ℝ := ∑ j, A.w j

/-- Rotated Lorentz constraints. Excess slack can always be assigned to a
letter. The equality convention makes the zero faces particularly simple. -/
def Valid (A : Column J) : Prop :=
  (∀ j, 0 ≤ A.w j) ∧ (∑ j, A.z j) = A.u ∧
  ∃ b : J → ℝ, (∀ j, 0 ≤ b j) ∧ (∑ j, b j) = A.u ∧ ∀ j, A.z j ^ 2 ≤ A.w j * b j

theorem valid_zero : (zero J).Valid := by
  refine ⟨fun _ => le_rfl, by simp [zero], fun _ => 0, fun _ => le_rfl, ?_, ?_⟩ <;>
    simp [zero]

theorem Valid.nonneg {A : Column J} (ha : A.Valid) : 0 ≤ A.u := by
  obtain ⟨b, hb, he, -⟩ := ha.2.2
  exact he ▸ sum_nonneg fun j _ => hb j

theorem Valid.bound {A : Column J} (ha : A.Valid) : A.u ≤ A.mass := by
  obtain ⟨b, hb, he, h⟩ := ha.2.2
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _ => ha.1 j)
    (fun j _ => hb j) (fun j _ => h j)
  rw [ha.2.1, he, sq] at hs
  rcases ha.nonneg.eq_or_lt with hz | hz
  · rw [← hz]
    exact sum_nonneg fun j _ => ha.1 j
  exact le_of_mul_le_mul_right hs hz

theorem Valid.merge [Fintype I] {A : I → Column J} (ha : ∀ i, (A i).Valid) :
    (whole A).Valid := by
  choose b hb he ht using fun i => (ha i).2.2
  refine ⟨fun j => sum_nonneg fun i _ => (ha i).1 j, ?_,
    fun j => ∑ i, b i j, fun j => sum_nonneg fun i _ => hb i j, ?_, ?_⟩
  · simp only [whole]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (ha i).2.1
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => he i
  exact fun j => sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => (ha i).1 j)
    (fun i _ => hb i j) (fun i _ => ht i j)

theorem Valid.scale {A : Column J} (ha : A.Valid) {t : ℝ} (ht : 0 ≤ t) :
    (A.scale t).Valid := by
  obtain ⟨b,hb,he,h⟩ := ha.2.2
  refine ⟨fun j => mul_nonneg ht (ha.1 j), ?_,
    fun j => t * b j, fun j => mul_nonneg ht (hb j), ?_, fun j => ?_⟩
  · simp only [Column.scale, ← mul_sum, ha.2.1]
  · simp only [Column.scale, ← mul_sum, he]
  simp only [Column.scale, mul_pow]
  linear_combination mul_le_mul_of_nonneg_left (h j) (sq_nonneg t)

theorem Valid.off {A : Column J} (ha : A.Valid) {j : J} (h : A.w j = 0) :
    A.z j = 0 := by
  obtain ⟨_, -, -, ht⟩ := ha.2.2
  have := ht j
  rw [h, zero_mul] at this
  exact le_antisymm (by nlinarith) (by nlinarith)

theorem Valid.zero_z {A : Column J} (ha : A.Valid) (h : A.u = 0) (j : J) :
    A.z j = 0 := by
  obtain ⟨b, hb, he, ht⟩ := ha.2.2
  have h0 : b j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => hb i)).mp (he.trans h) j (mem_univ _)
  have := ht j
  rw [h0, mul_zero] at this
  nlinarith

def flip (A : Column J) : Column J :=
  ⟨A.mass - A.u, A.w, fun j => A.w j - A.z j⟩

omit [Fintype J] in
theorem aux_slack {w z b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (he : z ^ 2 ≤ w * b) :
    0 ≤ w - 2 * z + b := by
  nlinarith only [hw, hb, he, sq_nonneg (w - b)]

theorem Valid.flip {A : Column J} (ha : A.Valid) : A.flip.Valid := by
  obtain ⟨b, hb, he, ht⟩ := ha.2.2
  refine ⟨ha.1, ?_, fun j => A.w j - 2 * A.z j + b j,
    fun j => aux_slack (ha.1 j) (hb j) (ht j), ?_, fun j => ?_⟩
  · simp only [Column.flip, sum_sub_distrib, mass, ha.2.1]
  · simp only [Column.flip, sum_add_distrib, sum_sub_distrib, ← mul_sum, mass, ha.2.1, he]
    ring
  simp only [Column.flip]
  linear_combination ht j

variable [DecidableEq J]

def raw (A : Column J) (U : Finset J) : ℝ := max 0 (A.u - ∑ j ∈ Uᶜ, A.w j)

def score (A : Column J) (U : Finset J) : ℝ := A.raw U - ∑ j ∈ U, A.z j

theorem score_scale (A : Column J) {t : ℝ} (ht : 0 ≤ t) (U : Finset J) :
    (A.scale t).score U = t * A.score U := by
  simp only [scale, score, raw, ← mul_sum, ← mul_sub, mul_sub t (max _ _),
    mul_max_of_nonneg _ _ ht, mul_zero]

theorem score_zero (U : Finset J) : (zero J).score U = 0 := by simp [zero, score, raw]

end Column

end CHSH.Centered
