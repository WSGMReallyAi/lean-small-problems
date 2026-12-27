module
public import LeanSmallProblems.CHSH.CenteredRecovery
public import Mathlib.Tactic.Module

/-! # Saturation forces a vector equation and an identifiable two-projection eigenvalue -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace

variable {J I H : Type*} [Fintype J] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point where the energy constraint is saturated. -/
structure Edge (J : Type*) [Fintype J] where
  target : Column J
  ratio : J → ℝ
  weights : ∀ j, 0 ≤ target.w j
  center : ∀ j, target.z j = ratio j * target.w j
  total : ∑ j, target.z j = target.u
  energy : ∑ j, ratio j ^ 2 * target.w j = target.u
  inner : target.InnerRow

theorem Edge.valid (L : Edge J) : L.target.Valid := by
  refine ⟨L.weights, L.total, fun j => (L.ratio j) ^ 2 * L.target.w j,
    fun j => mul_nonneg (sq_nonneg _) (L.weights j), L.energy, fun j => ?_⟩
  rw [L.center]
  exact le_of_eq (by ring)

namespace Probe
variable (B : Probe J H)

def K (j : J) : H →ₗ[ℝ] H :=
  LinearMap.id - B.P - B.Q j + B.P.comp (B.Q j) + (B.Q j).comp B.P

theorem K_apply (j : J) (v : H) :
    B.K j v = v - B.P v - B.Q j v + B.P (B.Q j v) + B.Q j (B.P v) := rfl

theorem K_symm (j : J) (v w : H) : ⟪B.K j v, w⟫ = ⟪v, B.K j w⟫ := by
  simp only [K_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    B.symm, B.symmQ]
  ring

theorem K_commP (j : J) (v : H) : B.K j (B.P v) = B.P (B.K j v) := by
  simp only [K_apply, map_sub, map_add, B.idem]
  abel

theorem K_commF (j : J) (v : H) : B.K j (B.Q j v) = B.Q j (B.K j v) := by
  simp only [K_apply, map_sub, map_add, B.idemQ]
  abel

theorem eig_orth {c d : ℝ} {v w : H} {j : J} (h : c ≠ d)
    (hv : B.K j v = c • v) (hw : B.K j w = d • w) : ⟪v, w⟫ = 0 := by
  have he := B.K_symm j v w
  rw [hv, hw, real_inner_smul_left, real_inner_smul_right] at he
  exact (mul_eq_zero.mp (show (c - d) * ⟪v, w⟫ = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr h)

theorem eigenvalue {v : H} {j : J} {r s : ℝ} (hne : r ≠ s)
    (he : B.P v = r • B.Q j v + s • (v - B.Q j v)) :
    B.K j v = (r * (1 - s) / (r - s)) • v := by
  have hf : B.Q j (B.P v) = r • B.Q j v := by
    rw [he, map_add, map_smul, map_smul, map_sub, B.idemQ, sub_self, smul_zero, add_zero]
  have hp : (r - s) • B.P (B.Q j v) = (1 - s) • B.P v := by
    have h := congrArg B.P he
    rw [B.idem, map_add, map_smul, map_smul, map_sub] at h
    calc
      _ = (r • B.P (B.Q j v) + s • (B.P v - B.P (B.Q j v))) - s • B.P v := by module
      _ = _ := by rw [← h]; module
  apply (smul_right_inj (M := H) (sub_ne_zero.mpr hne)).mp
  rw [B.K_apply, hf, smul_add, smul_add, hp, smul_smul, smul_smul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  rw [he]
  module

variable [DecidableEq J] [Nontrivial J]

theorem force (x : I → H) (L : Edge J)
    (he : ∀ U, profile (fun i => B.read (x i)) U = L.target.score U) (i : I)
    (hi : (B.read (x i)).Active) (j : J) :
    B.Q j (B.P (x i)) = L.ratio j • B.Q j (x i) := by
  let f := fun i => B.read (x i)
  obtain ⟨hu, hw, hz⟩ := recover (fun i => B.read_valid (x i)) L.valid L.inner he
  let E := fun i j => ‖B.Q j (B.P (x i)) - L.ratio j • B.Q j (x i)‖ ^ 2
  have h0 : ∑ i ∈ active f, ∑ j, E i j = 0 := by
    simp only [E, B.total_defect, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [sum_comm (f := fun i j => L.ratio j * (f i).z j),
        sum_comm (f := fun i j => L.ratio j ^ 2 * (f i).w j)]
    simp only [f, ← mul_sum, hu, hw, hz]
    have h : (∑ j, L.ratio j * L.target.z j) = L.target.u := by
      rw [← L.energy]
      exact sum_congr rfl fun j _ => by rw [L.center]; ring
    rw [h, L.energy]
    ring
  have hi' := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (s := univ) fun j _ => show 0 ≤ E i j from sq_nonneg _)).mp
    h0 i (active_mem.mpr hi)
  have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => show 0 ≤ E i j from sq_nonneg _)).mp
    hi' j (mem_univ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj))

theorem forced_eigenvalue (x : I → H) (L : Edge J) (j : J) (r s : ℝ)
    (hne : r ≠ s) (hr : L.ratio j = r) (hs : ∀ k, k ≠ j → L.ratio k = s)
    (he : ∀ U, profile (fun i => B.read (x i)) U = L.target.score U) (i : I)
    (hi : (B.read (x i)).Active) :
    B.K j (x i) = (r * (1 - s) / (r - s)) • x i := by
  apply B.eigenvalue hne
  have h (k : J) :
      B.Q k (B.P (x i)) = s • B.Q k (x i) +
        (if k = j then (r - s) • B.Q k (x i) else 0) := by
    rw [B.force x L he i hi k]
    by_cases hk : k = j
    · subst k; rw [hr, ite_eq_left rfl]; module
    rw [ite_eq_right hk, hs k hk, add_zero]
  have hh := sum_congr (s₁ := univ) rfl (fun k _ => h k)
  rw [B.total, sum_add_distrib, ← smul_sum, B.total, sum_ite_eq', ite_eq_left (mem_univ _)] at hh
  rw [hh]
  module

end Probe

end CHSH.Centered
