module
public import LeanSmallProblems.BlackHoles.RotationCouplingSimplex

/-! # Synchronized certificates for independently varying groups of fields -/
@[expose] public section
noncomputable section
namespace RotationCouplingProfiles
open RotationGramLift RotationCouplingSimplex
open scoped RealInnerProductSpace

variable {G : Type*} {I : G → Type*} [∀ g, Fintype (I g)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K L : Type*} [Fintype K]

def Fits (a : ∀ g, I g → V) (p : ∀ g, I g → ℝ) (C : G → G → ℝ) :=
  ∀ g h i, ⟪a g i, mean (a h) (p h)⟫ = C g h

theorem diagonal {a : ∀ g, I g → V} {p : ∀ g, I g → ℝ} {C : G → G → ℝ}
    (ha : Fits a p C) (g : G) : Test (a g) (p g) (C g g) :=
  (rows _ _ _).mpr (ha g g)

variable {A : ∀ g, K → I g → V} {P : ∀ g, L → I g → ℝ} {C : G → G → ℝ} {c : K → ℝ}

/-- A common list of probes fixes the mean of every group. -/
theorem anchors (hp : ∀ g l, ∑ i, P g l i = 1)
    (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (k₀ : K) {l₀ l₁ : L} (hne : l₀ ≠ l₁)
    (hg : ∀ k l, (k ≠ k₀ ∨ l ≠ l₁) →
      Fits (fun g => A g k) (fun g => P g l) C)
    (hm : Fits (fun g => blend (A g) c) (fun g => P g l₁) C) :
    ∃ b : G → V, (∀ g k l, mean (A g k) (P g l) = b g) ∧
      (∀ g h, ⟪b g, b h⟫ = C g h) ∧
      (∀ g h k i, ⟪A g k i - b g, b h⟫ = 0) := by
  let b := fun g => mean (blend (A g) c) (P g l₁)
  have he (g : G) (k : K) (l : L) : mean (A g k) (P g l) = b g :=
    joint_means (A := A g) (hp g) hc hpos k₀ hne
      (fun r s hr => diagonal (hg r s hr) g) (diagonal hm g) k l
  have hv (g h : G) (k : K) (i : I g) : ⟪A g k i, b h⟫ = C g h := by
    rw [← he h k l₀]
    exact hg k l₀ (.inr hne) g h i
  have hb (g h : G) : ⟪b g, b h⟫ = C g h := by
    calc
      _ = ⟪mean (A g k₀) (P g l₀), b h⟫ := congrArg (fun v => ⟪v, b h⟫) (he g k₀ l₀).symm
      _ = _ := by
        simp only [mean, sum_inner, real_inner_smul_left, hv, ← Finset.sum_mul, hp, one_mul]
  exact ⟨b, he, hb, fun g h k i => by rw [inner_sub_left, hv, hb, sub_self]⟩

/-- Each group now chooses its own coefficients, with no product of sample grids. -/
theorem independent [Fintype L] {b : G → V}
    (he : ∀ g k l, mean (A g k) (P g l) = b g)
    (hb : ∀ g h, ⟪b g, b h⟫ = C g h)
    (ho : ∀ g h k i, ⟪A g k i - b g, b h⟫ = 0)
    {t : K → ℝ} (ht : ∑ k, t k = 1)
    {u : G → L → ℝ} (hu : ∀ g, ∑ l, u g l = 1) :
    Fits (fun g => blend (A g) t) (fun g => blend (P g) (u g)) C := by
  intro g h i
  exact project (A := A h) (v := b h) (b := fun k => A g k i)
    (fun k => by rw [mix_weights, constant_mean (hu h) (he h k)])
    (fun k => by
      have hv := ho g h k i
      rw [inner_sub_left, hb] at hv
      exact sub_eq_zero.mp hv) ht

theorem synchronized [Fintype L] (hp : ∀ g l, ∑ i, P g l i = 1)
    (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (k₀ : K) {l₀ l₁ : L} (hne : l₀ ≠ l₁)
    (hg : ∀ k l, (k ≠ k₀ ∨ l ≠ l₁) →
      Fits (fun g => A g k) (fun g => P g l) C)
    (hm : Fits (fun g => blend (A g) c) (fun g => P g l₁) C)
    {t : K → ℝ} (ht : ∑ k, t k = 1)
    {u : G → L → ℝ} (hu : ∀ g, ∑ l, u g l = 1) :
    Fits (fun g => blend (A g) t) (fun g => blend (P g) (u g)) C := by
  obtain ⟨_,he,hb,ho⟩ := anchors hp hc hpos k₀ hne hg hm
  exact independent he hb ho ht hu

/-- Fixed weights need only the vertices plus one interior point. -/
theorem fixed {p : ∀ g, I g → ℝ} (hp : ∀ g, ∑ i, p g i = 1)
    (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (hg : ∀ k, Fits (fun g => A g k) p C)
    (hm : Fits (fun g => blend (A g) c) p C)
    {t : K → ℝ} (ht : ∑ k, t k = 1) :
    Fits (fun g => blend (A g) t) p C := by
  intro g h i
  have he := rigid (A := A h) (hp h) (hp h) hc hpos
    (fun k => diagonal (hg k) h) (diagonal hm h)
  apply project (A := A h) (b := fun k => A g k i) he _ ht
  intro k
  rw [← he k]
  exact hg k g h i

end RotationCouplingProfiles
