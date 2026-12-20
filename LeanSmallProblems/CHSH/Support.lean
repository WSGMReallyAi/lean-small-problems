module

public import LeanSmallProblems.CHSH.VolumeBlock

/-!
# Exact support on a two-setting block
The mixed scalar minor cancels between the two parts of R. The remaining
orientation operator is a contraction. The extremal moment argument also
covers vanishing volume and a vanishing radicand.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Volume

variable {H E V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def crossSq (a b u v : V) : ℝ :=
  ⟪a, b⟫ ^ 2 + ⟪a, v⟫ ^ 2 + ⟪b, u⟫ ^ 2 + ⟪u, v⟫ ^ 2

def valueSq (a b u v : V) (ω : ℝ) : ℝ :=
  base a b u v + 2 * Real.sqrt (rad a b u v + 2 * ω)

/-- P is the cross-party part. Q contains the two within-party bivectors.
D is the product of the two real complex structures and F also includes
the Alice orientation. Only an upper bound on its quadratic form is needed. -/
structure Expansion (a b u v : V) (ω : ℝ) (N R : Op H) where
  P : Op H
  Q : Op H
  D : Op H
  F : Op H
  sym : ∀ x y, ⟪N x, y⟫ = ⟪x, N y⟫
  sq : ∀ x, N (N x) = base a b u v • x + (2 : ℝ) • R x
  sum : ∀ x, R x = P x + Q x
  anti : ∀ x, P (Q x) = -Q (P x)
  pp : ∀ x, P (P x) = crossSq a b u v • x + (2 * minor a b u v) • D x
  qq : ∀ x, Q (Q x) = (area a u + area b v) • x - (2 * minor a b u v) • D x +
    (2 * ω) • F x
  bound : ∀ x, ⟪x, F x⟫ ≤ ⟪x, x⟫

variable {N R : Op H} {a b u v : V} {ω : ℝ}

lemma Expansion.square (g : Expansion a b u v ω N R) (x : H) :
    R (R x) = rad a b u v • x + (2 * ω) • g.F x := by
  rw [g.sum, g.sum, map_add, map_add, g.pp, g.qq, g.anti]
  unfold rad crossSq area
  module

lemma Expansion.symR (g : Expansion a b u v ω N R) (x y : H) :
    ⟪R x, y⟫ = ⟪x, R y⟫ := by
  have e : ⟪N (N x), y⟫ = ⟪x, N (N y)⟫ := by rw [g.sym, g.sym]
  simp only [g.sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at e
  linarith

theorem Expansion.upper (g : Expansion a b u v ω N R) (hω : 0 ≤ ω)
    {z : H} (hz : ⟪z, z⟫ = 1) :
    ⟪z, N z⟫ ^ 2 ≤ valueSq a b u v ω := by
  have cs := real_inner_mul_inner_self_le z (R z)
  rw [hz, one_mul, g.symR, g.square, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hz] at cs
  have bnd : ⟪z, R z⟫ ≤ Real.sqrt (rad a b u v + 2 * ω) := by
    have h : ⟪z, R z⟫ ^ 2 ≤ rad a b u v + 2 * ω := by
      linarith only [cs, mul_le_mul_of_nonneg_left ((g.bound z).trans_eq hz) hω]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)
  have c := real_inner_mul_inner_self_le z (N z)
  rw [hz, one_mul, g.sym, g.sq, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hz] at c
  unfold valueSq
  linarith

/-- Exact squared support of the block. The lower certificate is the same
as for the four-axis obstruction. No independence of the vectors is assumed. -/
theorem Expansion.exact (g : Expansion a b u v ω N R) (hω : 0 ≤ ω)
    {x : E} (B : Block a b u v ω R x) :
    IsGreatest {s : ℝ | ∃ z : H, ⟪z, z⟫ = 1 ∧ ⟪z, N z⟫ ^ 2 = s}
      (valueSq a b u v ω) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, zero, sqz⟩ := B.moments
    have h0 : 0 ≤ base a b u v := by
      unfold base
      exact add_nonneg (add_nonneg (add_nonneg real_inner_self_nonneg
        real_inner_self_nonneg) real_inner_self_nonneg) real_inner_self_nonneg
    have hr : 0 ≤ rad a b u v + 2 * ω := by
      have h := real_inner_self_nonneg (x := R z)
      rwa [g.symR, sqz, real_inner_smul_right, hz, mul_one] at h
    rcases hr.eq_or_lt with h | h
    · have hrz : R z = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [g.symR, sqz, ← h, zero_smul, inner_zero_right]
      unfold valueSq
      rw [← h, Real.sqrt_zero, mul_zero, add_zero]
      rcases h0.eq_or_lt with he | he
      · refine ⟨z, hz, le_antisymm ?_ (he ▸ sq_nonneg _)⟩
        have up := g.upper hω hz
        unfold valueSq at up
        rwa [← h, Real.sqrt_zero, mul_zero, add_zero] at up
      · have zn : z ≠ 0 := by intro e; simp [e] at hz
        exact eigen_of_square N zn he (by rw [g.sq, hrz, smul_zero, add_zero])
    · exact moment N R z hz zero h sqz g.sq (by positivity)
  · rintro _ ⟨z, hz, rfl⟩
    exact g.upper hω hz


/-- The gain for one pair when the two direction planes are orthogonal. -/
def align (r p : ℝ) : ℝ := r * p + Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - p ^ 2)

lemma align_le {r p : ℝ} (hr : r ^ 2 ≤ 1) (hp : p ^ 2 ≤ 1) :
    align r p ≤ 1 ∧ (align r p = 1 ↔ p = r) := by
  have h : 2 * (1 - align r p) = (p - r) ^ 2 +
      (Real.sqrt (1 - p ^ 2) - Real.sqrt (1 - r ^ 2)) ^ 2 := by
    unfold align
    linarith only [Real.sq_sqrt (sub_nonneg.mpr hr), Real.sq_sqrt (sub_nonneg.mpr hp)]
  have d : (p - r) ^ 2 ≤ 2 * (1 - align r p) := h.symm ▸
    le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨by linarith [sq_nonneg (p - r)], ?_, ?_⟩
  · intro eq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (p - r)]))
  · rintro rfl
    unfold align
    linarith [Real.sq_sqrt (sub_nonneg.mpr hr)]

/-- With unit weights, cross-orthogonal planes have squared support eight.
For two independent pairs the boundary has strictly smaller support. -/
theorem orthogonal_planes {r s p q : ℝ} (hr : r ^ 2 < 1) (hs : s ^ 2 < 1)
    (hp : p ^ 2 ≤ 1) (hq : q ^ 2 ≤ 1) :
    4 + 2 * (align r p + align s q) ≤ 8 ∧
      (4 + 2 * (align r p + align s q) = 8 ↔ p = r ∧ q = s) ∧
      (p ^ 2 = 1 ∨ q ^ 2 = 1 → 4 + 2 * (align r p + align s q) < 8) := by
  obtain ⟨a₁, a₂⟩ := align_le hr.le hp
  obtain ⟨b₁, b₂⟩ := align_le hs.le hq
  have hb : 4 + 2 * (align r p + align s q) ≤ 8 := by linarith
  have eq : 4 + 2 * (align r p + align s q) = 8 ↔ p = r ∧ q = s := by
    rw [← a₂, ← b₂]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h, g⟩
      linarith
  refine ⟨hb, eq, fun edge => lt_of_le_of_ne hb (fun h => ?_)⟩
  obtain ⟨rfl, rfl⟩ := eq.mp h
  rcases edge with h | h <;> linarith

end CHSH.Quantum.Volume
