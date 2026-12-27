module
public import LeanSmallProblems.CHSH.CenteredForce
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Spectral slices and their common mass on a possibly infinite-dimensional source -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Submodule
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Probe

variable (B : Probe J H)

/-- Orthogonality to the range avoids assumptions on finite multiplicities. -/
def level (j : J) (c : ℝ) : Submodule ℝ H :=
  (LinearMap.range (B.K j - c • LinearMap.id))ᗮ

theorem level_iff (j : J) (c : ℝ) (v : H) :
    v ∈ B.level j c ↔ B.K j v = c • v := by
  rw [level, mem_orthogonal]
  constructor
  · intro h
    let z := B.K j v - c • v
    have ht := h ((B.K j - c • LinearMap.id : H →ₗ[ℝ] H) z) (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      B.K_symm, real_inner_smul_left, ← real_inner_smul_right, ← inner_sub_right] at ht
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ht)
  intro h x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    B.K_symm, h, real_inner_smul_left, real_inner_smul_right, sub_self]

variable [CompleteSpace H]

instance completeLevel (j : J) (c : ℝ) : CompleteSpace (B.level j c) := by
  unfold level
  exact (Submodule.isClosed_orthogonal _).completeSpace_coe

def slice (j : J) (c : ℝ) : H →L[ℝ] H := (B.level j c).starProjection

theorem slice_eig (j : J) (c : ℝ) (v : H) : B.K j (B.slice j c v) = c • B.slice j c v :=
  (B.level_iff j c _).mp (starProjection_apply_mem _ _)

theorem slice_of {j : J} {c : ℝ} {v : H} (h : B.K j v = c • v) : B.slice j c v = v :=
  starProjection_eq_self_iff.mpr ((B.level_iff j c v).mpr h)

theorem slice_away {j : J} {c d : ℝ} {v : H} (h : B.K j v = c • v) (hne : c ≠ d) :
    B.slice j d v = 0 := by
  apply eq_starProjection_of_mem_of_inner_eq_zero (zero_mem _)
  intro w hw
  rw [sub_zero]
  exact B.eig_orth hne h ((B.level_iff _ _ _).mp hw)

theorem slice_comm (j : J) (c : ℝ) (T : H →ₗ[ℝ] H)
    (hs : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫)
    (ht : ∀ v, B.K j (T v) = T (B.K j v)) (v : H) :
    B.slice j c (T v) = T (B.slice j c v) := by
  have hm : ∀ u ∈ B.level j c, T u ∈ B.level j c := by
    intro u hu
    rw [B.level_iff, ht, (B.level_iff _ _ u).mp hu, map_smul]
  apply eq_starProjection_of_mem_of_inner_eq_zero (hm _ (starProjection_apply_mem _ _))
  intro w hw
  rw [← map_sub, hs]
  exact starProjection_inner_eq_zero _ _ (hm _ hw)

theorem slice_P (j : J) (c : ℝ) (v : H) :
    B.slice j c (B.P v) = B.P (B.slice j c v) :=
  B.slice_comm j c B.P B.symm (B.K_commP j) v

theorem slice_F (j : J) (c : ℝ) (v : H) :
    B.slice j c (B.Q j v) = B.Q j (B.slice j c v) :=
  B.slice_comm j c _ (B.symmQ j) (B.K_commF j) v

theorem slice_sum (j : J) (C : Finset ℝ) (v : H) :
    ∑ c ∈ C, ‖B.slice j c v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let f := fun c => B.slice j c v
  have h1 (c : ℝ) : ⟪v, f c⟫ = ‖f c‖ ^ 2 := by
    have ht := starProjection_inner_eq_zero v (f c)
      ((B.level_iff _ _ _).mpr (B.slice_eig j c v))
    rw [inner_sub_left] at ht
    change ⟪v, f c⟫ - ⟪f c, f c⟫ = 0 at ht
    rw [real_inner_self_eq_norm_sq] at ht
    exact sub_eq_zero.mp ht
  have h2 (c : ℝ) (hc : c ∈ C) : ⟪f c, ∑ t ∈ C, f t⟫ = ‖f c‖ ^ 2 := by
    rw [inner_sum, sum_eq_single_of_mem c hc, real_inner_self_eq_norm_sq]
    exact fun d _ h => B.eig_orth h.symm (B.slice_eig j c v) (B.slice_eig j d v)
  have ht := sq_nonneg ‖v - ∑ c ∈ C, f c‖
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ c ∈ C, f c),
    inner_sum, sum_inner, sum_congr rfl h2] at ht
  simp only [h1] at ht
  change (∑ c ∈ C, ‖f c‖ ^ 2) ≤ _
  linarith

end Probe

namespace Strategy
variable {X : Type*} {A : X → Type*} [∀ x, Fintype (A x)] (S : Strategy J H X A)

def Symmetric : Prop := ∀ x a v w, ⟪S.op x a v, w⟫ = ⟪v, S.op x a w⟫

theorem commK (j : J) (x : X) (a : A x) (v : H) :
    S.B.K j (S.op x a v) = S.op x a (S.B.K j v) := by
  simp only [Probe.K_apply, map_sub, map_add, S.commP, S.commQ]

theorem commSlice [CompleteSpace H] (hs : S.Symmetric) (j : J) (c : ℝ)
    (x : X) (a : A x) (v : H) :
    S.B.slice j c (S.op x a v) = S.op x a (S.B.slice j c v) :=
  S.B.slice_comm j c _ (hs x a) (S.commK j x a) v

end Strategy

end CHSH.Centered
