module

public import LeanSmallProblems.CHSH.SpinStability

/-! # Size of the off-diagonal Clifford triple

The squared norm of the alternating triple on a unit vector is four
times a Gram determinant. Removing the first axis gives the exact
matrix element between opposite eigenspaces.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tilt

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : E →ₗ[ℝ] Op H}

def gram3 (c f d : E) :=
  ⟪c, c⟫ * ⟪f, f⟫ * ⟪d, d⟫ + 2 * ⟪c, f⟫ * ⟪f, d⟫ * ⟪c, d⟫ -
    ⟪c, c⟫ * ⟪f, d⟫ ^ 2 - ⟪f, f⟫ * ⟪c, d⟫ ^ 2 - ⟪d, d⟫ * ⟪c, f⟫ ^ 2

def volumeSq (e c f d : E) := gram3 c (f - ⟪e, f⟫ • e) d

lemma same_first (g : Rank.Clifford G) (c : E) (v w : H) :
    ⟪G c v, G c w⟫ = ⟪c, c⟫ * ⟪v, w⟫ := by
  rw [g.sym c, square g, real_inner_smul_right]

lemma reorder (g : Rank.Clifford G) (c f d : E) (v : H) :
    triple (G c) (G f) (G d) v = (2:ℝ) •
      (G c (G f (G d v)) - (⟪c, f⟫ • G d v - ⟪c, d⟫ • G f v + ⟪f, d⟫ • G c v)) := by
  have h₁ := congrArg (G d) (g.anti c f v)
  have h₂ := g.anti c d (G f v)
  have h₃ := congrArg (G c) (g.anti f d v)
  simp only [map_add, map_smul] at h₁ h₃
  rw [tri]
  linear_combination (norm := module) -h₁ + h₂ - h₃

lemma blade_norm (g : Rank.Clifford G) (c f d : E) {v : H} (hv : ⟪v, v⟫ = 1) :
    let T := triple (G c) (G f) (G d)
    ⟪T v, T v⟫ = 4 * gram3 c f d := by
  let A := G c (G f (G d v))
  have ac : ⟪A, G c v⟫ = ⟪c, c⟫ * ⟪f, d⟫ := by
    unfold A
    rw [same_first g, g.sym f, g.data.diag, hv, mul_one, real_inner_comm f d]
  have af : ⟪A, G f v⟫ = 2 * ⟪c, f⟫ * ⟪f, d⟫ - ⟪f, f⟫ * ⟪c, d⟫ := by
    unfold A
    rw [g.sym c, eq_sub_of_add_eq (g.anti c f v), inner_sub_right, real_inner_smul_right,
      same_first g, g.sym f, g.data.diag, g.data.diag, hv, real_inner_comm f d,
      real_inner_comm c d]
    ring
  have ad : ⟪A, G d v⟫ = ⟪d, d⟫ * ⟪c, f⟫ := by
    unfold A
    rw [g.sym c, g.data.diag, g.data.diag, hv, real_inner_comm c f]
    ring
  have aa : ⟪A, A⟫ = ⟪c, c⟫ * (⟪f, f⟫ * ⟪d, d⟫) := by
    unfold A
    rw [same_first g, same_first g, same_first g, hv, mul_one]
  dsimp only
  rw [reorder g]
  let B := ⟪c, f⟫ • G d v - ⟪c, d⟫ • G f v + ⟪f, d⟫ • G c v
  change ⟪(2:ℝ) • (A - B), (2:ℝ) • (A - B)⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_comm A B, aa]
  have ij (a b : E) : ⟪G a v, G b v⟫ = ⟪a, b⟫ := by rw [g.data.diag, hv, mul_one]
  simp only [B, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, ac, af, ad, ij, gram3,
    real_inner_comm c f, real_inner_comm c d, real_inner_comm f d]
  ring

lemma tri_perp (g : Rank.Clifford G) {e c f d : E} (ec : ⟪e, c⟫ = 0)
    (ef : ⟪e, f⟫ = 0) (ed : ⟪e, d⟫ = 0) (v : H) (hv : G e v = v) :
    G e (triple (G c) (G f) (G d) v) = -triple (G c) (G f) (G d) v := by
  simp only [tri, map_sub, swap g ec, swap g ef, swap g ed, hv, map_neg, neg_neg]
  module

lemma tri_off (g : Rank.Clifford G) {e c d : E} (f : E)
    (ec : ⟪e, c⟫ = 0) (ed : ⟪e, d⟫ = 0)
    {v y : H} (hv : G e v = v) (hy : G e y = -y) :
    ⟪y, triple (G c) (G (f - ⟪e, f⟫ • e)) (G d) v⟫ =
    ⟪y, triple (G c) (G f) (G d) v⟫ := by
  have orth (a b : E) (ea : ⟪e, a⟫ = 0) (eb : ⟪e, b⟫ = 0) :
      ⟪y, G a (G b v)⟫ = 0 := by
    have eq := g.sym e y (G a (G b v))
    rw [hy, inner_neg_left, swap g ea, swap g eb, hv, map_neg, neg_neg] at eq
    linarith
  simp only [tri, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    swap g ec, swap g ed, hv, map_neg, inner_sub_right, real_inner_smul_right,
    inner_neg_right, orth c d ec ed, orth d c ed ec, neg_zero, mul_zero, sub_zero]

theorem mixed_volume (g : Rank.Clifford G) {e c f d : E} (he : ⟪e, e⟫ = 1)
    (ec : ⟪e, c⟫ = 0) (ed : ⟪e, d⟫ = 0)
    {v : H} (hv : G e v = v) (nv : ⟪v, v⟫ = 1)
    (pos : 0 < volumeSq e c f d) :
    ∃ y : H, G e y = -y ∧ ⟪y, y⟫ = 1 ∧
      ⟪y, triple (G c) (G f) (G d) v⟫ ^ 2 = 4 * volumeSq e c f d := by
  let a := f - ⟪e, f⟫ • e
  let z := triple (G c) (G a) (G d) v
  have size : ⟪z, z⟫ = 4 * volumeSq e c f d := blade_norm g c a d nv
  have nz : ‖z‖ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq] at size
    exact fun h => by rw [h] at size; linarith
  have ez : G e z = -z := tri_perp g ec
    (by rw [show a = _ from rfl, inner_sub_right, real_inner_smul_right, he, mul_one, sub_self])
    ed v hv
  have ey : G e (‖z‖⁻¹ • z) = -(‖z‖⁻¹ • z) := by rw [map_smul, ez, smul_neg]
  refine ⟨_, ey, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [← tri_off g f ec ed hv ey, ← size]
  change ⟪‖z‖⁻¹ • z, z⟫ ^ 2 = ⟪z, z⟫
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp

end CHSH.Quantum.Tilt
