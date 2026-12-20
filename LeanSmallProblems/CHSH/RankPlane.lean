module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Tactic.Linarith

/-!
# Trace-preserving perturbations in a real two-plane

The two generators below are the real analogue of the traceless local
perturbations in Oszmaniec et al., arXiv:1609.06139, Lemma 7.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module
namespace CHSH.Quantum.Rank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev EndR (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →ₗ[ℝ] E

def outer (x y : E) : EndR E := (innerₗ E y).smulRight x

@[simp] lemma outer_apply (x y z : E) : outer x y z = ⟪y, z⟫ • x := rfl

@[simp] lemma outer_trace [FiniteDimensional ℝ E] (x y : E) : trace ℝ E (outer x y) = ⟪y, x⟫ :=
  trace_smulRight _ _

variable {A : EndR E}

structure Plane (A : EndR E) where
  u : E
  v : E
  xx : ⟪A u, A u⟫ = 1
  yy : ⟪A v, A v⟫ = 1
  xy : ⟪A u, A v⟫ = 0

lemma plane [FiniteDimensional ℝ E] (h : 2 ≤ finrank ℝ (range A)) : Nonempty (Plane A) := by
  let b := stdOrthonormalBasis ℝ (range A)
  let i : Fin (finrank ℝ (range A)) := ⟨0, by omega⟩
  let j : Fin (finrank ℝ (range A)) := ⟨1, by omega⟩
  have hn (k) : ⟪(b k : E), (b k : E)⟫ = 1 := by
    change ⟪b k, b k⟫ = 1
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  obtain ⟨u, hu⟩ := (b i).property
  obtain ⟨v, hv⟩ := (b j).property
  refine ⟨⟨u, v, hu.symm ▸ hn i, hv.symm ▸ hn j, ?_⟩⟩
  rw [hu, hv]
  exact b.orthonormal.inner_eq_zero (show i ≠ j by simp [i, j])

lemma single [FiniteDimensional ℝ E] (h : finrank ℝ (range A) ≤ 1) (ha : A.IsSymmetric) :
    A = 0 ∨ ∃ x, ⟪x, x⟫ = 1 ∧ A = trace ℝ E A • outer x x := by
  by_cases he : finrank ℝ (range A) = 0
  · exact Or.inl (range_eq_bot.mp (Submodule.finrank_eq_zero.mp he))
  have h1 : finrank ℝ (range A) = 1 := by omega
  let b := stdOrthonormalBasis ℝ (range A)
  let i : Fin (finrank ℝ (range A)) := ⟨0, by omega⟩
  let x := (b i : E)
  have hx : ⟪x, x⟫ = 1 := by
    change ⟪b i, b i⟫ = 1
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  have proj (y : E) : A y = ⟪x, A y⟫ • x := by
    let w : range A := ⟨A y, y, rfl⟩
    have hw := b.sum_repr' w
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hne =>
      False.elim (hne (Fin.ext (by have := j.isLt; simp only [i]; omega))))] at hw
    exact congrArg Subtype.val hw.symm
  have eq : A = ⟪x, A x⟫ • outer x x := by
    ext y
    rw [LinearMap.smul_apply, outer_apply, smul_smul]
    conv => lhs; rw [proj y, ← ha, proj x, real_inner_smul_left]
  have tr : trace ℝ E A = ⟪x, A x⟫ := by
    conv => lhs; rw [eq, map_smul, outer_trace, hx, smul_eq_mul, mul_one]
  exact Or.inr ⟨x, hx, by rw [tr]; exact eq⟩

lemma control (ha : A.IsPositive) (u z : E) :
    ⟪A u, z⟫ ^ 2 ≤ (1 + ⟪A u, u⟫) ^ 2 * ⟪A z, z⟫ := by
  have h := ha.inner_nonneg_left ((1 + ⟪A u, u⟫) • z - ⟪A u, z⟫ • u)
  have eq : ⟪A z, u⟫ = ⟪A u, z⟫ := by rw [ha.1, real_inner_comm]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, eq] at h
  linarith only [h, mul_nonneg (add_nonneg zero_le_one (ha.inner_nonneg_left u))
    (sq_nonneg ⟪A u, z⟫)]

namespace Plane

def dir (p : Plane A) : (ℝ × ℝ) →ₗ[ℝ] EndR E :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (outer (A p.u) (A p.u) - outer (A p.v) (A p.v)) +
  (LinearMap.snd ℝ ℝ ℝ).smulRight (outer (A p.u) (A p.v) + outer (A p.v) (A p.u))

lemma apply (p : Plane A) (c : ℝ × ℝ) (z : E) :
    p.dir c z = c.1 • (⟪A p.u, z⟫ • A p.u - ⟪A p.v, z⟫ • A p.v) +
      c.2 • (⟪A p.v, z⟫ • A p.u + ⟪A p.u, z⟫ • A p.v) := rfl

lemma tr [FiniteDimensional ℝ E] (p : Plane A) (c : ℝ × ℝ) : trace ℝ E (p.dir c) = 0 := by
  simp only [dir, LinearMap.add_apply, smulRight_apply, map_add, map_sub, map_smul, outer_trace,
    p.xx, p.yy, real_inner_comm (A p.u) (A p.v), p.xy, sub_self, add_zero, smul_zero]

lemma sym (p : Plane A) (c : ℝ × ℝ) : (p.dir c).IsSymmetric := by
  intro z w
  simp only [apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm z (A p.u),
    real_inner_comm z (A p.v)]
  ring

lemma faithful (p : Plane A) {c : ℝ × ℝ} (h : p.dir c = 0) : c = 0 := by
  have e : p.dir c (A p.u) = 0 := by rw [h]; rfl
  simp only [apply, p.xx, real_inner_comm (A p.u) (A p.v), p.xy, one_smul, zero_smul,
    sub_zero, zero_add] at e
  have x := congrArg (inner ℝ (A p.u)) e
  have y := congrArg (inner ℝ (A p.v)) e
  simp only [inner_add_right, real_inner_smul_right, p.xx, p.yy, real_inner_comm (A p.u) (A p.v),
    p.xy, mul_zero, mul_one, zero_add, add_zero, inner_zero_right] at x y
  exact Prod.ext x y

lemma scalar_bound (a b x y : ℝ) :
    |a * (x * x - y * y) + b * (y * x + x * y)| ≤ (|a| + |b|) * (x ^ 2 + y ^ 2) := by
  have hx : |x * x - y * y| ≤ x ^ 2 + y ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hy : |y * x + x * y| ≤ x ^ 2 + y ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (x + y), sq_nonneg (x - y)]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

lemma bound (p : Plane A) (ha : A.IsPositive) (c : ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |⟪p.dir c z, z⟫| ≤ C * ⟪A z, z⟫ := by
  refine ⟨(|c.1| + |c.2|) * ((1 + ⟪A p.u, p.u⟫) ^ 2 + (1 + ⟪A p.v, p.v⟫) ^ 2),
    by positivity, fun z => ?_⟩
  simp only [apply, inner_add_left, inner_sub_left, real_inner_smul_left]
  apply (scalar_bound _ _ _ _).trans
  rw [mul_assoc, add_mul ((1 + ⟪A p.u, p.u⟫) ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (control ha p.u z) (control ha p.v z)) (by positivity)

end Plane

lemma perturb {D : EndR E} (ha : A.IsPositive) (hd : D.IsSymmetric)
    {C t : ℝ} (hc : ∀ z, |⟪D z, z⟫| ≤ C * ⟪A z, z⟫) (ht : |t| * C ≤ 1) :
    (A + t • D).IsPositive := by
  constructor
  · intro z w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, ha.1 z w, hd z w]
  intro z
  change 0 ≤ ⟪(A + t • D) z, z⟫
  rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left]
  have h : |t * ⟪D z, z⟫| ≤ ⟪A z, z⟫ := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (hc z) (abs_nonneg t)).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (ha.inner_nonneg_left z) ht
  linarith [(abs_le.mp h).1]

end CHSH.Quantum.Rank
