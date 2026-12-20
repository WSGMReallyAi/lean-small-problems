module

public import LeanSmallProblems.CHSH.SpinLimit

/-!
# Extending one finite-dimensional direction space without changing its data
The residual map records the part of the Clifford relation still missing.
Every step removes one direction while copying scalar replies exactly.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Limit
open Spin

variable {J I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o : J → I} {n : J → E} {t : J → ℝ} {b : J → ℝ → Prop}

structure Partial (o : J → I) (n : J → E) (t : J → ℝ) (b : J → ℝ → Prop) (K : Type)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  A : E →ₗ[ℝ] Op K
  B : J → Op K
  w : K
  R : E →ₗ[ℝ] E
  unit : ⟪w, w⟫ = 1
  sym : ∀ x, (A x).IsSymmetric
  anti : ∀ x y z, A x (A y z) + A y (A x z) = (2 * (⟪x, y⟫ - ⟪R x, R y⟫)) • z
  hb : ∀ j, Observable (B j)
  ab : ∀ j x, Function.Commute (A x) (B j)
  bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j)
  val : ∀ j, ⟪A (n j) w, B j w⟫ = t j
  scal : ∀ j c, b j c → ∀ x, B j x = c • x

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def start (V : Submodule ℝ E) [FiniteDimensional ℝ V] (mem : ∀ j, n j ∈ V)
    (s : Strategy V K o) (val : s.table (fun j => ⟨n j, mem j⟩) = t)
    (scal : ∀ j c, b j c → ∀ x, s.B j x = c • x) : Partial o n t b K where
  A := s.A.comp V.orthogonalProjectionOnto.toLinearMap
  B := s.B
  w := s.w
  R := LinearMap.id - V.starProjection.toLinearMap
  unit := s.unit
  sym := fun _ => s.ha.sym _
  anti := by
    intro x y z
    let p := V.orthogonalProjectionOnto
    have eq : ⟪p x, p y⟫ = ⟪x, y⟫ - ⟪x - (p x : E), y - (p y : E)⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, ← Submodule.coe_inner,
        ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      unfold p
      ring
    exact (s.ha.anti (p x) (p y) z).trans (congrArg (fun r : ℝ => (2 * r) • z) eq)
  hb := s.hb
  ab := fun j _ => s.ab j _
  bc := s.bc
  val := by
    intro j
    have eq : V.orthogonalProjectionOnto (n j) = ⟨n j, mem j⟩ :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (mem j))
    change ⟪s.A (V.orthogonalProjectionOnto (n j)) s.w, s.B j s.w⟫ = _
    rw [eq]
    exact congrFun val j
  scal := scal

namespace Partial

variable (s : Partial o n t b K) (u : E)

def coord : E →ₗ[ℝ] ℝ where
  toFun x := ⟪u, s.R x⟫
  map_add' := by intros; simp [inner_add_right]
  map_smul' := by intros; simp [real_inner_smul_right]

def splitAxis : E →ₗ[ℝ] Next E where
  toFun x := WithLp.toLp 2 (s.coord u x, x)
  map_add' := by intros; apply extSum <;> simp
  map_smul' := by intros; apply extSum <;> simp

def remove : E →ₗ[ℝ] E := s.R - (s.coord u).smulRight u

lemma remove_eq (x : E) : s.remove u x = s.R x - ⟪u, s.R x⟫ • u := rfl

def step (hu : ⟪u, u⟫ = 1) : Partial o n t b (D K) where
  A := (extend s.A).comp (s.splitAxis u)
  B := fun j => lift (s.B j)
  w := (√2)⁻¹ • pair s.w s.w
  R := s.remove u
  unit := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num), dot, fst, snd, s.unit]
    norm_num
  sym := by
    intro x v w
    simp only [LinearMap.comp_apply, dot, extend_apply, fst, snd, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [s.sym _ v.snd, s.sym _ v.fst]
    ring
  anti := by
    intro x y v
    have eq : ⟪x, y⟫ - ⟪s.remove u x, s.remove u y⟫ =
        ⟪x, y⟫ - ⟪s.R x, s.R y⟫ + s.coord u x * s.coord u y := by
      simp only [remove_eq, coord, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, hu, real_inner_comm u (s.R x)]
      ring
    apply extD <;>
      simp only [eq, LinearMap.comp_apply, splitAxis, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.toLp_fst, WithLp.toLp_snd, extend_apply, WithLp.add_fst, WithLp.add_snd,
        WithLp.smul_fst, WithLp.smul_snd, fst, snd, map_add, map_sub, map_smul]
    · rw [eq_sub_of_add_eq (s.anti x y v.fst)]
      module
    · rw [eq_sub_of_add_eq (s.anti x y v.snd)]
      module
  hb := fun j => lift_obs (s.hb j)
  ab := by
    intro j x v
    apply extD <;> simp [splitAxis, extend_apply, lift_apply, s.ab j x _]
  bc := fun i j h => lift_commute (s.bc i j h)
  val := by
    intro j
    simp only [LinearMap.comp_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [dot]
    simp only [splitAxis, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_snd, extend_apply,
      lift_apply, fst, snd, inner_add_left, inner_sub_left, s.val]
    ring
  scal := by
    intro j c h x
    exact extD (s.scal j c h x.fst) (s.scal j c h x.snd)

lemma approximate (s : Partial o n t b K) (F : Finset E) :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℝ L)
      (p : Partial o n t b L), ∀ x ∈ F, p.R x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨K, inferInstance, inferInstance, s, by simp⟩
  | @insert x F _ ih =>
    obtain ⟨L, g, sp, p, hp⟩ := ih
    by_cases h : p.R x = 0
    · exact ⟨L, g, sp, p, by simpa [h] using hp⟩
    let y := p.R x
    let v := ‖y‖⁻¹ • y
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hv : ⟪v, v⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, show v = _ from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), inv_mul_cancel₀ hn, one_pow]
    refine ⟨D L, inferInstance, inferInstance, p.step v hv, ?_⟩
    simp only [Finset.mem_insert, forall_eq_or_imp]
    refine ⟨?_, fun z hz => ?_⟩
    · change y - ⟪v, y⟫ • v = 0
      unfold v
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul,
        show ‖y‖⁻¹ * ‖y‖ ^ 2 * ‖y‖⁻¹ = 1 by field_simp, one_smul, sub_self]
    change p.remove v z = 0
    rw [remove_eq, hp z hz, inner_zero_right, zero_smul, sub_self]

end Partial
end CHSH.Quantum.Limit
