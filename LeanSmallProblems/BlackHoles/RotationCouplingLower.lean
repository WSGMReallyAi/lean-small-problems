module
public import LeanSmallProblems.BlackHoles.RotationCouplingSimplex
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A sharp lower bound for pointwise common-profile tests -/
@[expose] public section
noncomputable section
namespace RotationCouplingLower
open RotationGramLift RotationCouplingSimplex
open scoped RealInnerProductSpace

variable {I K L S : Type*} [Fintype I] [Fintype K] [Fintype L]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def readout (t : K → ℝ) (u : L → ℝ) (f : K × L → ℝ) : ℝ :=
  ∑ k, t k * ∑ l, u l * f (k,l)

def probes (t : S → K → ℝ) (u : S → L → ℝ) : (K × L → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f j := readout (t j) (u j) f
  map_add' f g := by
    ext j
    simp only [readout, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext j
    simp only [readout, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem blind [Fintype S] (t : S → K → ℝ) (u : S → L → ℝ)
    (h : Fintype.card S < Fintype.card K * Fintype.card L) :
    ∃ f : K × L → ℝ, f ≠ 0 ∧ ∀ j, readout (t j) (u j) f = 0 := by
  have hn : ¬ Function.Injective (probes t u) := by
    intro hi
    have hb := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod] at hb
    exact h.not_ge hb
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨f,hf,h0⟩ := hn
  exact ⟨f,h0,fun j => congrFun hf j⟩

/-- The weight vectors p are linearly independent, witnessed by a right inverse d. -/
def Dual (p : L → I → ℝ) (d : I → L → ℝ) : Prop :=
  ∀ (g : L → ℝ) l, ∑ i, p l i * (∑ r, d i r * g r) = g l

def liftRows (v w : V) (d : I → L → ℝ) (f : K × L → ℝ) (k : K) (i : I) :=
  v + (∑ r, d i r * f (k,r)) • w

omit [Fintype K] in
theorem lifted_mean {p : L → I → ℝ} {d : I → L → ℝ} (hd : Dual p d)
    (hp : ∀ l, ∑ i, p l i = 1) (v w : V) (f : K × L → ℝ) (k : K) (l : L) :
    mean (liftRows v w d f k) (p l) = v + f (k,l) • w := by
  simp only [mean, liftRows, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    hp, one_smul]
  rw [hd (fun r => f (k,r)) l]

theorem probe_mean {p : L → I → ℝ} {d : I → L → ℝ} (hd : Dual p d)
    (hp : ∀ l, ∑ i, p l i = 1) (v w : V) (f : K × L → ℝ)
    {t : K → ℝ} {u : L → ℝ} (ht : ∑ k, t k = 1) (hu : ∑ l, u l = 1) :
    mean (blend (liftRows v w d f) t) (blend p u) = v + readout t u f • w := by
  rw [swap]
  simp_rw [mix_weights, lifted_mean hd hp]
  simp only [mean, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    ht, hu, one_smul, readout]

/-- Any undersized set of probes can pass while a vertex pair fails. -/
theorem lower [Fintype S] {p : L → I → ℝ} {d : I → L → ℝ} (hd : Dual p d)
    (hp : ∀ l, ∑ i, p l i = 1) {v w : V} (hw : w ≠ 0) (ho : ⟪w, v⟫ = 0)
    {t : S → K → ℝ} {u : S → L → ℝ}
    (ht : ∀ j, ∑ k, t j k = 1) (hu : ∀ j, ∑ l, u j l = 1)
    (h : Fintype.card S < Fintype.card K * Fintype.card L) :
    ∃ A : K → I → V, (∀ j, Test (blend A (t j)) (blend p (u j)) ⟪v,v⟫) ∧
      ¬ ∀ k l, Test (A k) (p l) ⟪v,v⟫ := by
  obtain ⟨f,hf,h0⟩ := blind t u h
  refine ⟨liftRows v w d f, ?_, ?_⟩
  · intro j
    rw [rows, probe_mean hd hp _ _ _ (ht j) (hu j), h0 j, zero_smul, add_zero]
    intro i
    simp only [blend, mean, sum_inner, real_inner_smul_left, liftRows, inner_add_left,
      ho, mul_zero, add_zero, ← Finset.sum_mul, ht, one_mul]
  intro H
  apply hf
  funext z
  obtain ⟨k,l⟩ := z
  have he := average (H k l) (hp l)
  rw [lifted_mean hd hp] at he
  have hv : ⟪v,w⟫ = 0 := by rw [real_inner_comm, ho]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ho, hv, mul_zero, add_zero, zero_add, add_eq_left] at he
  have hw' : ⟪w,w⟫ ≠ 0 := mt (inner_self_eq_zero.mp) hw
  rcases mul_eq_zero.mp he with h' | h'
  · exact h'
  · exact (mul_eq_zero.mp h').resolve_right hw'

end RotationCouplingLower
