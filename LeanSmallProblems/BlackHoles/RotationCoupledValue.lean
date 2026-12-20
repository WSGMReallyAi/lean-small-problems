module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import LeanSmallProblems.BlackHoles.RotationFlowComparison

/-! # Comparing reduced minima without assuming a branch of critical points -/
@[expose] public section
noncomputable section
namespace RotationCoupledValue
open scoped RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {I : Type*} [Fintype I]

def mix (a : I → V) (c : I → ℝ) := ∑ i, c i • a i

def dominates (a : I → V) (b : I → W) :=
  ∀ c, ‖mix a c‖ ^ 2 ≤ ‖mix b c‖ ^ 2

theorem pair (a : I → V) (c : I → ℝ) (v : V) :
    ⟪mix a c, v⟫ = ∑ i, c i * ⟪a i, v⟫ := by
  simp only [mix, sum_inner, real_inner_smul_left]

/-- Orthogonal projection realizes the shortest lift even for singular Gram matrices. -/
theorem least (b : I → W) (c : I → ℝ) (w : W)
    (h : ∀ i, ⟪b i, w⟫ = ⟪b i, mix b c⟫) :
    ‖w‖ ^ 2 = ‖mix b c‖ ^ 2 + ‖w - mix b c‖ ^ 2 := by
  have hh : ⟪mix b c, w⟫ = ⟪mix b c, mix b c⟫ := by
    rw [pair, pair]
    simp_rw [h]
  rw [real_inner_self_eq_norm_sq, real_inner_comm] at hh
  rw [norm_sub_sq_real, hh]
  ring

/-- Comparison for arbitrary scalar dimensions, assuming a lift of the same exponent. -/
theorem compare {a : I → V} {b : I → W} (hg : dominates a b)
    (c : I → ℝ) (v : V) (h : ∀ i, ⟪a i, v⟫ = ⟪b i, mix b c⟫) :
    ‖mix b c‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hp : ⟪mix a c, v⟫ = ⟪mix b c, mix b c⟫ := by
    rw [pair, pair]
    simp_rw [h]
  have hd := sq_nonneg ‖mix a c - v‖
  rw [norm_sub_sq_real, hp, real_inner_self_eq_norm_sq] at hd
  linarith [hg c]

def build (a : I → V) : (I → ℝ) →ₗ[ℝ] V where
  toFun := mix a
  map_add' x y := by simp [mix, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [mix, mul_smul, Finset.smul_sum]

/-- The same contraction works on every field value and partial derivative. -/
theorem transport [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (a : I → V) (b : I → W) :
    dominates a b ↔ ∃ T : V →ₗ[ℝ] W, (∀ v, ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2) ∧
      ∀ i v, ⟪b i, T v⟫ = ⟪a i, v⟫ := by
  classical
  constructor
  · intro hd
    let B := build b
    let A := build a
    obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr B.surjective_rangeRestrict)
    let L := A.comp g
    have hL (c : I → ℝ) : L (B.rangeRestrict c) = A c := by
      have hx : B (g (B.rangeRestrict c)) = B c := by
        have hh := LinearMap.congr_fun hg (B.rangeRestrict c)
        exact congrArg Subtype.val hh
      have hy : B (g (B.rangeRestrict c) - c) = 0 := by rw [map_sub, hx, sub_self]
      have hz : ‖A (g (B.rangeRestrict c) - c)‖ ^ 2 ≤ ‖B (g (B.rangeRestrict c) - c)‖ ^ 2 :=
        hd _
      rw [hy, norm_zero, map_sub] at hz
      change A (g (B.rangeRestrict c)) = A c
      exact sub_eq_zero.mp (norm_eq_zero.mp (by
        nlinarith [norm_nonneg (A (g (B.rangeRestrict c)) - A c)]))
    let T := B.range.subtype.comp (LinearMap.adjoint L)
    have hT (i : I) (v : V) : ⟪b i, T v⟫ = ⟪a i, v⟫ := by
      let e : I → ℝ := fun j => if j = i then 1 else 0
      have he : ⟪B e, T v⟫ = ⟪A e, v⟫ := by
        change ⟪B.rangeRestrict e, LinearMap.adjoint L v⟫ = _
        rw [LinearMap.adjoint_inner_right, hL]
      simpa [B,A,e,build,mix,ite_smul] using he
    refine ⟨T,?_,hT⟩
    intro v
    obtain ⟨c,hc⟩ : T v ∈ B.range := (LinearMap.adjoint L v).property
    change mix b c = T v at hc
    rw [← hc]
    exact compare hd c v (fun i => by rw [hc, hT])
  · rintro ⟨T,ht,hT⟩ c
    have hp : ⟪mix b c, T (mix a c)⟫ = ⟪mix a c, mix a c⟫ := by
      rw [pair, pair]
      simp_rw [hT]
    have h := sq_nonneg ‖mix b c - T (mix a c)‖
    rw [norm_sub_sq_real, hp, real_inner_self_eq_norm_sq] at h
    linarith [ht (mix a c)]

/-- Common parameter space for electric and magnetic coefficients, twist and scalar cost. -/
structure Profile (I : Type*) where
  base : ℝ
  rate : I → ℝ
  pos : ∀ i, 0 ≤ rate i

variable {S : Set (Profile I)} {p q : Profile I} {x y : I → ℝ}

def cost (p : Profile I) (x : I → ℝ) := p.base + ∑ i, x i * p.rate i
def Active (S : Set (Profile I)) (x : I → ℝ) (p : Profile I) :=
  p ∈ S ∧ ∀ q ∈ S, cost p x ≤ cost q x

theorem support (h : Active S x p) (g : Active S y q) :
    cost q y - cost p x ≤ ∑ i, (y i - x i) * p.rate i := by
  have H := g.2 p h.1
  simp only [cost, sub_mul, Finset.sum_sub_distrib] at *
  linarith

theorem slopes (h : Active S x p) (g : Active S y q) :
    ∑ i, (y i - x i) * (q.rate i - p.rate i) ≤ 0 := by
  have H := support h g
  have G := support g h
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at *
  linarith

theorem increasing (h : Active S x p) (g : Active S y q) (hle : ∀ i, x i ≤ y i) :
    cost p x ≤ cost q y := by
  apply (h.2 q g.1).trans
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hle i) (q.pos i))

theorem concavity (h : Active S x p) (g : Active S y q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {w : Profile I} (hw : Active S (fun i => u * x i + v * y i) w) :
    u * cost p x + v * cost q y ≤ cost w (fun i => u * x i + v * y i) := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.2 w hw.1) hu)
    (mul_le_mul_of_nonneg_left (g.2 w hw.1) hv)).trans_eq ?_
  simp only [cost, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linear_combination w.base * hs

/-- Undo the auxiliary scaling before reading physical data. -/
theorem rescale {b : ℝ} (hb : b ≠ 0) (J u v : ℝ) :
    (J / b * v) * (b * u) = J * (v * u) ∧ b ^ 2 * (J / b) ^ 2 = J ^ 2 := by
  constructor <;> field_simp

end RotationCoupledValue
