module

public import LeanSmallProblems.CHSH.Operator

/-!
# Two weighted planar frames
The receivers need not use the same frame. Only operators belonging to different
parties must commute. The trine calculation at the end is a scalar bound after
reducing a branch with one entangled receiver to its Bloch coordinates.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum

structure Frame (I : Type*) [Fintype I] where
  μ : I → ℝ
  z : I → ℝ
  x : I → ℝ
  pos : ∀ i, 0 ≤ μ i
  total : ∑ i, μ i = 1
  unit : ∀ i, z i ^ 2 + x i ^ 2 = 1
  zz : ∑ i, μ i * z i ^ 2 = 1 / 2
  xx : ∑ i, μ i * x i ^ 2 = 1 / 2
  zx : ∑ i, μ i * (z i * x i) = 0

namespace Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I J : Type*} [Fintype I] [Fintype J]

def avg (f : Frame I) (a : I → ℝ) (u : I → H) := ∑ i, (f.μ i * a i) • u i

lemma energy (f : Frame I) (u : I → H) (hu : ∀ i, ⟪u i, u i⟫ ≤ 1) :
    ⟪f.avg f.z u, f.avg f.z u⟫ + ⟪f.avg f.x u, f.avg f.x u⟫ ≤ 1 / 2 := by
  let p := f.avg f.z u
  let q := f.avg f.x u
  have step (i : I) :
      4 * (f.μ i * f.z i) * ⟪u i, p⟫ + 4 * (f.μ i * f.x i) * ⟪u i, q⟫ ≤
      f.μ i + 4 * (f.μ i * f.z i ^ 2) * ⟪p, p⟫ + 4 * (f.μ i * f.x i ^ 2) * ⟪q, q⟫ +
        8 * (f.μ i * (f.z i * f.x i)) * ⟪p, q⟫ := by
    have h := mul_nonneg (f.pos i) (real_inner_self_nonneg (x :=
      u i - (2 * f.z i) • p - (2 * f.x i) • q))
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (u i) p, real_inner_comm (u i) q, real_inner_comm p q] at h
    linarith only [h, mul_le_mul_of_nonneg_left (hu i) (f.pos i)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  have identity (a : I → ℝ) (v : H) :
      ∑ i, 4 * (f.μ i * a i) * ⟪u i, v⟫ = 4 * ⟪f.avg a u, v⟫ := by
    simp only [avg, sum_inner, real_inner_smul_left, Finset.mul_sum, mul_assoc]
  simp only [Finset.sum_add_distrib, identity, ← Finset.sum_mul, ← Finset.mul_sum,
    f.total, f.zz, f.xx, f.zx] at h
  change ⟪p, p⟫ + ⟪q, q⟫ ≤ 1 / 2
  change 4 * ⟪p, p⟫ + 4 * ⟪q, q⟫ ≤ _ at h
  linarith

variable {Z X : Op H}

lemma orth (hz : Observable Z) (hx : Observable X) (anti : ∀ v, Z (X v) = -X (Z v))
    (f : Frame I) (g : Frame J) (a : I → ℝ) (b : J → ℝ)
    (B : I → Op H) (C : J → Op H)
    (hb : ∀ i, Observable (B i)) (hc : ∀ j, Observable (C j))
    (zb : ∀ i, Function.Commute Z (B i)) (xb : ∀ i, Function.Commute X (B i))
    (zc : ∀ j, Function.Commute Z (C j)) (xc : ∀ j, Function.Commute X (C j))
    (bc : ∀ i j, Function.Commute (B i) (C j)) (w : H) :
    ⟪Z (f.avg a (fun i => B i w)), X (g.avg b (fun j => C j w))⟫ = 0 := by
  have step (i : I) (j : J) : ⟪Z (B i w), X (C j w)⟫ = 0 := by
    have h : ⟪Z (B i w), X (C j w)⟫ = -⟪X (C j w), Z (B i w)⟫ := by
      rw [hz.symm, anti, inner_neg_right, (hb i).symm, ← xb i, ← zb i, bc i j,
        zc j, xc j, ← (hc j).symm, ← hx.symm]
    rw [real_inner_comm (Z (B i w))] at h
    linarith
  simp only [avg, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, step, mul_zero, Finset.sum_const_zero]

def score (f : Frame I) (Z X : Op H) (B : I → Op H) (w : H) :=
  ⟪w, Z (f.avg f.z (fun i => B i w))⟫ + ⟪w, X (f.avg f.x (fun i => B i w))⟫

lemma crossed {w p q : H} (hw : ⟪w, w⟫ = 1) (hz : Observable Z) (hx : Observable X)
    (h : ⟪Z p, X q⟫ = 0) (a b : ℝ) :
    (a * ⟪w, Z p⟫ + b * ⟪w, X q⟫) ^ 2 ≤ a ^ 2 * ⟪p, p⟫ + b ^ 2 * ⟪q, q⟫ := by
  have k := real_inner_mul_inner_self_le w (a • Z p + b • X q)
  simp only [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm (Z p) (X q), h, hw] at k
  linarith only [k, mul_le_mul_of_nonneg_left (hz.bound p) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (hx.bound q) (sq_nonneg b)]

theorem disk (f : Frame I) (g : Frame J) (w : H) (hw : ⟪w, w⟫ = 1)
    (hz : Observable Z) (hx : Observable X) (anti : ∀ v, Z (X v) = -X (Z v))
    (B : I → Op H) (C : J → Op H)
    (hb : ∀ i, Observable (B i)) (hc : ∀ j, Observable (C j))
    (zb : ∀ i, Function.Commute Z (B i)) (xb : ∀ i, Function.Commute X (B i))
    (zc : ∀ j, Function.Commute Z (C j)) (xc : ∀ j, Function.Commute X (C j))
    (bc : ∀ i j, Function.Commute (B i) (C j)) :
    f.score Z X B w ^ 2 + g.score Z X C w ^ 2 ≤ 1 := by
  let a := f.score Z X B w
  let b := g.score Z X C w
  let p := f.avg f.z (fun i => B i w)
  let q := f.avg f.x (fun i => B i w)
  let r := g.avg g.z (fun j => C j w)
  let s := g.avg g.x (fun j => C j w)
  have h₁ : ⟪Z p, X s⟫ = 0 := orth hz hx anti f g _ _ B C hb hc zb xb zc xc bc w
  have h₂ : ⟪Z r, X q⟫ = 0 :=
    orth hz hx anti g f _ _ C B hc hb zc xc zb xb (fun j i => (bc i j).symm) w
  have he : ⟪p, p⟫ + ⟪q, q⟫ ≤ 1 / 2 := f.energy _ fun i => ((hb i).bound w).trans_eq hw
  have hf : ⟪r, r⟫ + ⟪s, s⟫ ≤ 1 / 2 := g.energy _ fun j => ((hc j).bound w).trans_eq hw
  have aux : ((a * ⟪w, Z p⟫ + b * ⟪w, X s⟫) + (b * ⟪w, Z r⟫ + a * ⟪w, X q⟫)) ^ 2 ≤
      a ^ 2 + b ^ 2 := by
    linarith only [crossed hw hz hx h₁ a b, crossed hw hz hx h₂ b a,
      mul_le_mul_of_nonneg_left he (sq_nonneg a), mul_le_mul_of_nonneg_left hf (sq_nonneg b),
      sq_nonneg ((a * ⟪w, Z p⟫ + b * ⟪w, X s⟫) - (b * ⟪w, Z r⟫ + a * ⟪w, X q⟫))]
  have id : (a * ⟪w, Z p⟫ + b * ⟪w, X s⟫) + (b * ⟪w, Z r⟫ + a * ⟪w, X q⟫) = a ^ 2 + b ^ 2 := by
    rw [show a = ⟪w, Z p⟫ + ⟪w, X q⟫ from rfl, show b = ⟪w, Z r⟫ + ⟪w, X s⟫ from rfl]
    ring
  rw [id] at aux
  change a ^ 2 + b ^ 2 ≤ 1
  nlinarith [sq_nonneg (a ^ 2 + b ^ 2 - 1)]
end Frame

namespace Trine

/-- In coordinates along the nearest trine axis, the two remaining
perpendicular components are (d + v) / 2 and (d - v) / 2 with d² = 3u². -/
theorem branch {u v d y z a b : ℝ} (hd : d ^ 2 = 3 * u ^ 2)
    (hy : y ^ 2 + ((d + v) / 2) ^ 2 ≤ 1) (hz : z ^ 2 + ((d - v) / 2) ^ 2 ≤ 1) :
    a * (1 + y + z) + b * (2 * u) ≤ a + 2 * Real.sqrt (a ^ 2 + 4 * b ^ 2 / 3) := by
  have h : (y + z) ^ 2 + 3 * u ^ 2 ≤ 4 := by
    linarith only [hd, hy, hz, sq_nonneg (y - z), sq_nonneg v]
  have hp : 0 ≤ a ^ 2 + 4 * b ^ 2 / 3 := by positivity
  have k : (a * (y + z) + b * (2 * u)) ^ 2 ≤ (2 * Real.sqrt (a ^ 2 + 4 * b ^ 2 / 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp]
    linarith only [mul_le_mul_of_nonneg_left h hp, sq_nonneg (3 * a * u - 2 * b * (y + z))]
  have hh := le_of_sq_le_sq k (by positivity)
  linarith

/-- The bound is attained along a trine axis if the quantum receiver has
at least as much weight as the spectator, after normalising the first weight. -/
theorem axis {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ u y : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ y ∧ y ^ 2 + 3 * u ^ 2 / 4 = 1 ∧
      (1 + y + y) + b * (2 * u) = 1 + 2 * Real.sqrt (1 + 4 * b ^ 2 / 3) := by
  let r := Real.sqrt (1 + 4 * b ^ 2 / 3)
  have hr : 0 < r := by unfold r; positivity
  have eq : r ^ 2 = 1 + 4 * b ^ 2 / 3 := Real.sq_sqrt (by positivity)
  refine ⟨4 * b / (3 * r), 1 / r, by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity), one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]
  · field_simp
    linarith
  · change (1 + 1 / r + 1 / r) + b * (2 * (4 * b / (3 * r))) = 1 + 2 * r
    field_simp
    linarith

theorem strict_gap : 1 + 2 * Real.sqrt (7 / 3) < 3 * Real.sqrt 2 := by
  have h : Real.sqrt (7 / 3) < 8 / 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 / 3 by norm_num)]
  have k : (7 : ℝ) / 5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

end Trine
end CHSH.Quantum
