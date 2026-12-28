module

public import Mathlib

/-!
# 固定格点与一个额外点：带总次数界的二元长除法

外层变量是列，内层变量是行。首一且列次数等于总次数时，
消元保留总次数界。这里允许任意域。
-/

@[expose] public section
namespace Erdos677.AnchorDivision
open Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {F G : K[X][Y]} {d k : ℕ}

/-- 每个非零列系数的行次数加列号不超过给定总次数。 -/
def bound {R : Type*} [CommRing R] (k : ℕ) (G : R[X][Y]) : Prop :=
  ∀ j, G.coeff j ≠ 0 → j + (G.coeff j).natDegree ≤ k

theorem bound.outer {R : Type*} [CommRing R] {G : R[X][Y]} (h : bound k G) : G.natDegree ≤ k := by
  by_cases hg : G = 0
  · simp [hg]
  have := h G.natDegree (leadingCoeff_ne_zero.mpr hg)
  omega

theorem bound.sub (h : bound k F) (g : bound k G) : bound k (F - G) := by
  intro j
  rw [coeff_sub]
  intro hn
  have ha : F.coeff j ≠ 0 ∨ G.coeff j ≠ 0 := by
    by_contra! hh
    exact hn (by rw [hh.1, hh.2, sub_zero])
  have hj : j ≤ k := ha.elim (fun he ↦ (Nat.le_add_right _ _).trans (h j he))
    (fun he ↦ (Nat.le_add_right _ _).trans (g j he))
  have hb (P : K[X][Y]) (hp : bound k P) : j + (P.coeff j).natDegree ≤ k := by
    by_cases e : P.coeff j = 0
    · simpa [e] using hj
    exact hp j e
  have := natDegree_sub_le (F.coeff j) (G.coeff j)
  have := hb F h
  have := hb G g
  omega

theorem bound.eliminate (h : bound k G) (g : bound F.natDegree F)
    (hg : G ≠ 0) (hle : F.natDegree ≤ G.natDegree) :
    bound k (G - F * (C G.leadingCoeff * X ^ (G.natDegree - F.natDegree))) := by
  apply h.sub
  rw [← mul_assoc, mul_comm F (C _)]
  intro j
  rw [coeff_mul_X_pow']
  split
  · rw [coeff_C_mul]
    intro hne
    have ht := g (j - (G.natDegree - F.natDegree)) (right_ne_zero_of_mul hne)
    have hl := h G.natDegree (leadingCoeff_ne_zero.mpr hg)
    rw [coeff_natDegree] at hl
    have he := natDegree_mul_le (p := G.leadingCoeff)
      (q := F.coeff (j - (G.natDegree - F.natDegree)))
    omega
  · simp

/-- 由标准首一除法的递降公式直接得到余式总次数界。 -/
theorem remainder (hf : F.Monic) (hF : bound F.natDegree F)
    {G : K[X][Y]} (hG : bound k G) : bound k (G %ₘ F) := by
  by_cases hn : G.degree < F.degree
  · rw [(modByMonic_eq_self_iff hf).mpr hn]
    exact hG
  have hl : F.degree ≤ G.degree := le_of_not_gt hn
  have hg : G ≠ 0 := by
    intro he
    rw [he, degree_zero] at hl
    exact hf.ne_zero (degree_eq_bot.mp (le_bot_iff.mp hl))
  let Z := C G.leadingCoeff * X ^ (G.natDegree - F.natDegree)
  have hlt : (G - F * Z).degree < G.degree := div_wf_lemma ⟨hl,hg⟩ hf
  have hr : G %ₘ F = (G - F * Z) %ₘ F := by
    apply (div_modByMonic_unique (f := G) (Z + (G - F * Z) /ₘ F)
      ((G - F * Z) %ₘ F) hf ?_).2
    exact ⟨by rw [modByMonic_eq_sub_mul_div]; ring, degree_modByMonic_lt _ hf⟩
  rw [hr]
  exact remainder hf hF (G := G - F * Z) (hG.eliminate hF hg (natDegree_le_natDegree hl))
termination_by G
decreasing_by exact hlt

/-- 等价的行特化顺序。 -/
noncomputable def fiber (F : K[X][Y]) (x : K) := F.map (evalRingHom x)

theorem coeff_fiber (F : K[X][Y]) (x : K) (j : ℕ) :
    (fiber F x).coeff j = (F.coeff j).eval x := by
  rw [fiber, coeff_map]
  rfl

theorem fiber_eval (F : K[X][Y]) (x y : K) :
    (fiber F x).eval y = F.evalEval x y := by
  rw [fiber, eval_map]
  simpa [evalEval] using (eval₂_hom (p := F) (evalRingHom x) (C y))

theorem fiber_monic (hf : F.Monic) (x : K) :
    (fiber F x).Monic ∧ (fiber F x).natDegree = F.natDegree :=
  ⟨hf.map _, hf.natDegree_map _⟩

theorem common {x y : K} (hf : F.evalEval x y = 0) (hg : G.evalEval x y = 0) :
    (G %ₘ F).evalEval x y = 0 := by
  rw [modByMonic_eq_sub_mul_div, evalEval_sub, evalEval_mul, hf, hg, zero_mul, sub_zero]

end Erdos677.AnchorDivision
