module

public import LeanSmallProblems.Erdos677.AnchorProfile

/-!
# 除去同时消失的整行

若余式在 h 行上整零，则除去 h 个不同的一次行因子。
同一个商保留这些行以外的全部零点，特别是给定的额外点。
-/

@[expose] public section
namespace Erdos677.AnchorStrip
open Polynomial Finset AnchorDivision AnchorProfile
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {F G R : K[X][Y]} {S : Finset K}
  {T : K → Finset K} {k : ℕ}

noncomputable def base (S : Finset K) : K[X] := ∏ x ∈ S, (X - C x)

theorem monic (S : Finset K) : (base S).Monic :=
  monic_prod_X_sub_C id S

theorem degree (S : Finset K) : (base S).natDegree = S.card := by
  rw [base, natDegree_prod _ _ (fun x _ ↦ X_sub_C_ne_zero x)]
  simp

theorem at_root {x : K} (h : x ∈ S) : (base S).eval x = 0 := by
  rw [base, eval_prod]
  exact prod_eq_zero h (by simp)

theorem away {x : K} (h : x ∉ S) : (base S).eval x ≠ 0 := by
  rw [base, eval_prod]
  refine prod_ne_zero_iff.mpr fun a ha ↦ ?_
  simpa using sub_ne_zero.mpr (show x ≠ a from fun he ↦ h (he.symm ▸ ha))

theorem divide (h : ∀ x ∈ S, fiber R x = 0) : C (base S) ∣ R := by
  rw [C_dvd_iff_dvd_coeff]
  intro j
  apply prod_dvd_of_coprime
  · exact fun _ _ _ _ he ↦ pairwise_coprime_X_sub_C Function.injective_id he
  · intro x hx
    rw [dvd_iff_isRoot, IsRoot.def, ← coeff_fiber, h x hx, coeff_zero]

theorem strip (hb : bound k R) (hn : R ≠ 0) (h : ∀ x ∈ S, fiber R x = 0) :
    ∃ W : K[X][Y], R = C (base S) * W ∧ W ≠ 0 ∧ bound (k - S.card) W ∧
      W.natDegree = R.natDegree ∧
      ∀ x ∉ S, ∀ y, R.evalEval x y = 0 ↔ W.evalEval x y = 0 := by
  obtain ⟨W,hw⟩ := divide h
  have hs := (monic S).ne_zero
  refine ⟨W,hw,right_ne_zero_of_mul (hw ▸ hn),?_,?_,?_⟩
  · intro j hj
    rw [hw] at hb
    have h₁ : (C (base S) * W).coeff j ≠ 0 := by rw [coeff_C_mul]; exact mul_ne_zero hs hj
    have h₂ := hb j h₁
    rw [coeff_C_mul, natDegree_mul hs hj, degree] at h₂
    omega
  · rw [hw,natDegree_C_mul hs]
  · intro x hx y
    rw [hw,evalEval_mul,evalEval_C,mul_eq_zero,or_iff_right (away hx)]

/-- 选出全部命中数超过余式次数的行。可以包含低于满行的行。 -/
theorem residual (hf : F.Monic) (hF : bound F.natDegree F)
    (hG : bound k G) (hn : ¬F ∣ G) (ha : vanishes F S T) (hb : vanishes G S T)
    (E : Finset K) (hs : E ⊆ S) (ht : ∀ x ∈ E, (G %ₘ F).natDegree < (T x).card) :
    ∃ W : K[X][Y], W ≠ 0 ∧ bound (k - E.card) W ∧ W.natDegree = (G %ₘ F).natDegree ∧
      ∀ x ∉ E, ∀ y, F.evalEval x y = 0 → G.evalEval x y = 0 → W.evalEval x y = 0 := by
  have he : vanishes (G %ₘ F) S T := fun x hx y hy ↦ common (ha x hx y hy) (hb x hx y hy)
  have hr : G %ₘ F ≠ 0 := mt (modByMonic_eq_zero_iff_dvd hf).mp hn
  obtain ⟨W,_,hw,hd,hm,hv⟩ := strip (remainder hf hF hG) hr
    (fun x hx ↦ erase he (hs hx) (ht x hx))
  exact ⟨W,hw,hd,hm,fun x hx y h₁ h₂ ↦ (hv x hx y).mp (common h₁ h₂)⟩

end Erdos677.AnchorStrip
