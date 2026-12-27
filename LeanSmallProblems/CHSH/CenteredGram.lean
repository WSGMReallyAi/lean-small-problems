module
public import LeanSmallProblems.CHSH.CenteredCost
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # From a common Gram matrix to simultaneous orthogonal changes of frame -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Submodule

variable {T E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflections suffice, even for singular Gram data and an incomplete ambient space. -/
theorem rotate_on (v w : T → E) (h : ∀ i j, ⟪v i, v j⟫ = ⟪w i, w j⟫) (s : Finset T) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, U (v i) = w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,hU⟩ := ih
    have he : ‖U (v i)‖ = ‖w i‖ := by
      rw [U.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
    refine ⟨U.trans (ℝ ∙ (U (v i) - w i))ᗮ.reflection, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact reflection_sub he
    change (ℝ ∙ (U (v i) - w i))ᗮ.reflection (U (v j)) = w j
    refine Eq.trans
      ((reflection_eq_self_iff (K := (ℝ ∙ (U (v i) - w i))ᗮ) (U (v j))).mpr ?_) (hU j hj)
    rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_left, U.inner_map_map,
      h, hU j hj, sub_self]

theorem rotate [Finite T] (v w : T → E) (h : ∀ i j, ⟪v i, v j⟫ = ⟪w i, w j⟫) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (v i) = w i := by
  let := Fintype.ofFinite T
  obtain ⟨U,hU⟩ := rotate_on v w h univ
  exact ⟨U, fun i => hU i (mem_univ _)⟩

abbrev Space (A : Type*) := EuclideanSpace ℝ A
abbrev Bundle (A E : Type*) := PiLp 2 (fun _ : A => E)

namespace Bundle
variable {A J : Type*} [Fintype A]

def act (L : A → E →ₗ[ℝ] E) : Bundle A E →ₗ[ℝ] Bundle A E where
  toFun v := WithLp.toLp 2 (fun a => L a (v a))
  map_add' v w := PiLp.ext fun a => map_add (L a) (v a) (w a)
  map_smul' t v := PiLp.ext fun a => map_smul (L a) t (v a)

omit [Fintype A] in
@[simp] theorem act_apply (L : A → E →ₗ[ℝ] E) (v : Bundle A E) (a : A) :
    act L v a = L a (v a) := rfl

theorem symm (L : A → E →ₗ[ℝ] E) (h : ∀ a v w, ⟪L a v, w⟫ = ⟪v, L a w⟫)
    (v w : Bundle A E) : ⟪act L v, w⟫ = ⟪v, act L w⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact sum_congr rfl fun a _ => h a _ _

theorem norm_sq (v : Bundle A E) : ‖v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply v v]

variable [Fintype J]

def direct (B : A → Probe J E) : Probe J (Bundle A E) where
  P := act fun a => (B a).P
  Q j := act fun a => (B a).Q j
  idem v := PiLp.ext fun a => (B a).idem (v a)
  symm := symm _ fun a => (B a).symm
  idemQ j v := PiLp.ext fun a => (B a).idemQ j (v a)
  symmQ j := symm _ fun a => (B a).symmQ j
  total v := by
    refine PiLp.ext fun a => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact (B a).total (v a)

theorem direct_read (B : A → Probe J E) (v : Bundle A E) :
    (direct B).read v = Column.whole fun a => (B a).read (v a) := by
  ext
  · exact norm_sq _
  · exact norm_sq _
  exact PiLp.inner_apply _ _

end Bundle

end CHSH.Centered
