module
public import LeanSmallProblems.BlackHoles.RotationCouplingSimplex
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Optimality when the charge ratios are fixed -/
@[expose] public section
noncomputable section
namespace RotationCouplingSigns
open RotationGramLift RotationCouplingSimplex
open scoped RealInnerProductSpace

variable {K S : Type*} [Fintype K] [Fintype S]

def evals (t : S → K → ℝ) : (K → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f j := ∑ k, t j k * f k
  map_add' f g := by
    ext
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- At most n probes in affine dimension n-1 cannot distinguish constant magnitude. -/
theorem signs {t : S → K → ℝ} (ht : ∀ j, ∑ k, t j k = 1)
    (hk : 1 < Fintype.card K) (hs : Fintype.card S ≤ Fintype.card K) :
    ∃ f : K → ℝ, (∀ j, (∑ k, t j k * f k) ^ 2 = 1) ∧
      ∃ z : K → ℝ, ∑ k, z k = 1 ∧ ∑ k, z k * f k = 0 := by
  classical
  by_cases h : Function.Injective (evals t)
  · have hc := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi, Module.finrank_pi] at hc
    have he := le_antisymm hc hs
    have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi, Module.finrank_pi, he])).mp h
    let _ := Fintype.one_lt_card_iff_nontrivial.mp (he ▸ hk : 1 < Fintype.card S)
    obtain ⟨j,l,hjl⟩ := exists_pair_ne S
    obtain ⟨f,hf⟩ := hu (fun i => if i = j then 1 else -1)
    have heval (i : S) : ∑ k, t i k * f k = if i = j then 1 else -1 := congrFun hf i
    refine ⟨f, ?_, fun k => (t j k + t l k) / 2, ?_, ?_⟩
    · intro i
      rw [heval]
      split <;> norm_num
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ht, ht]
      norm_num
    · simp_rw [div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib,
        heval]
      norm_num [hjl.symm]
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at h
    push Not at h
    obtain ⟨g,hg,hne⟩ := h
    obtain ⟨l,hl⟩ : ∃ l, g l ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    refine ⟨fun k => 1 - g k / g l, ?_, fun k => if k = l then 1 else 0, by simp, ?_⟩
    · intro j
      have hz : ∑ k, t j k * g k = 0 := congrFun hg j
      simp only [mul_sub, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div,
        ht, hz, zero_div, sub_zero, one_pow]
    · simp [ite_mul, div_self hl]

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem scaled {p : I → ℝ} (hp : ∑ i, p i = 1) (v : V) (f t : K → ℝ) :
    Test (blend (fun k (_ : I) => f k • v) t) p ⟪v,v⟫ ↔
      (∑ k, t k * f k) ^ 2 * ⟪v,v⟫ = ⟪v,v⟫ := by
  let b := ∑ k, t k * f k
  have he (i : I) : blend (fun k (_ : I) => f k • v) t i = b • v := by
    simp only [blend, mean, smul_smul, ← Finset.sum_smul, b]
  rw [rows, constant_mean hp he]
  have hv (i : I) :
      ⟪blend (fun k (_ : I) => f k • v) t i, b • v⟫ = b ^ 2 * ⟪v,v⟫ := by
    rw [he, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
  constructor
  · intro h
    have hi : Nonempty I := by
      by_contra! h0
      simp at hp
    obtain ⟨i⟩ := hi
    exact (hv i).symm.trans (h i)
  · exact fun h i => (hv i).trans h

theorem fixed_lower {t : S → K → ℝ} (ht : ∀ j, ∑ k, t j k = 1)
    (hk : 1 < Fintype.card K) (hs : Fintype.card S ≤ Fintype.card K)
    {p : I → ℝ} (hp : ∑ i, p i = 1) {v : V} (hv : v ≠ 0) :
    ∃ A : K → I → V, (∀ j, Test (blend A (t j)) p ⟪v,v⟫) ∧
      ∃ z : K → ℝ, ∑ k, z k = 1 ∧ ¬ Test (blend A z) p ⟪v,v⟫ := by
  obtain ⟨f,hf,z,hz,h0⟩ := signs ht hk hs
  refine ⟨fun k _ => f k • v, ?_, z, hz, ?_⟩
  · intro j
    rw [scaled hp, hf, one_mul]
  · rw [scaled hp, h0, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact Ne.symm (mt inner_self_eq_zero.mp hv)

end RotationCouplingSigns
