module

public import LeanSmallProblems.CHSH.SpinTriple

/-! # A perturbative obstruction without spectral or chirality assumptions -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tilt

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Form (P F C D : Op H) (t s : ℝ) (v x z y : H) :=
  ⟪P v, v⟫ + ⟪F x, x⟫ - ⟪F z, z⟫ - ⟪P y, y⟫ +
    2 * t * (⟪x, C y⟫ + ⟪z, C v⟫) + 2 * s * (⟪x, D v⟫ + ⟪z, D y⟫)

def Bound (P F C D : Op H) (m : ℝ) :=
  ∀ (v x z y : H) (t s : ℝ), 2 * Form P F C D t s v x z y ≤
    (2 + t ^ 2 + m * s ^ 2) * (⟪v, v⟫ + ⟪x, x⟫ + ⟪z, z⟫ + ⟪y, y⟫)

lemma cubic_zero (L a b : ℝ)
    (h : ∀ t : ℝ, 4 * t ^ 3 * L ≤ a * t ^ 4 + b * t ^ 6) : L = 0 := by
  have side (l : ℝ) (g : ∀ t : ℝ, 4 * t ^ 3 * l ≤ a * t ^ 4 + b * t ^ 6) : l ≤ 0 := by
    by_contra! pos
    let r := 1 + |a| + |b|
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨t, ht, ub⟩ := exists_between (lt_min zero_lt_one (div_pos pos hr))
    obtain ⟨hu, hl⟩ := lt_min_iff.mp ub
    have e := mul_lt_mul_of_pos_left ((lt_div_iff₀ hr).mp hl) (pow_pos ht 3)
    have ha := mul_le_mul_of_nonneg_right (le_abs_self a) (show 0 ≤ t ^ 4 by positivity)
    have hb := mul_le_mul_of_nonneg_right (le_abs_self b) (show 0 ≤ t ^ 6 by positivity)
    have f := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le hu.le
      (show 4 ≤ (6:ℕ) by norm_num)) (abs_nonneg b)
    unfold r at e
    linarith only [e, ha, hb, f, g t, pow_pos ht 4, mul_pos (pow_pos ht 3) pos]
  exact le_antisymm (side L h) (neg_nonpos.mp (side (-L) (fun t => by linarith only [h (-t)])))

lemma stationary {P F C D : Op H} {m : ℝ} (bound : Bound P F C D m)
    {v x z y : H} (hv : P v = v) (hy : P y = -y)
    (hx : x - F x = C y) (hz : z + F z = C v)
    (eq : 2 * (⟪x, C y⟫ + ⟪z, C v⟫) = ⟪v, v⟫ + ⟪y, y⟫) :
    ⟪x, D v⟫ + ⟪z, D y⟫ = 0 := by
  apply cubic_zero _ (⟪x, x⟫ + ⟪z, z⟫ + m * (⟪v, v⟫ + ⟪y, y⟫)) (m * (⟪x, x⟫ + ⟪z, z⟫))
  intro t
  have h := bound v (t • x) (t • z) y t (t ^ 2)
  simp only [Form, hv, hy, map_smul, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left, real_inner_comm x (F x), real_inner_comm z (F z)] at h
  rw [← hx, ← hz, inner_sub_right, inner_add_right] at h eq
  linarith only [h, congrArg (fun a : ℝ => t ^ 2 * a) eq]

variable {G : E →ₗ[ℝ] Op H}

lemma diag (g : Rank.Clifford G) {e f : E} {v : H} {s : ℝ}
    (hv : G e v = s • v) (hs : s ^ 2 = 1) :
    ⟪G f v, v⟫ = s * ⟪e, f⟫ * ⟪v, v⟫ := by
  have h := g.data.diag v e f
  rw [hv, real_inner_smul_left, real_inner_comm (G f v)] at h
  linarith only [congrArg (fun x => s * x) h, congrArg (fun x => x * ⟪G f v, v⟫) hs]

lemma cost (g : Rank.Clifford G) {e c : E} (f : E) (perp : ⟪e, c⟫ = 0)
    {v : H} {s : ℝ} (hv : G e v = s • v) (hs : s ^ 2 = 1) :
    ⟪G f (G c v), G c v⟫ = -s * ⟪e, f⟫ * (⟪c, c⟫ * ⟪v, v⟫) := by
  have h : G e (G c v) = -s • G c v := by rw [swap g perp, hv, map_smul, neg_smul]
  rw [diag g h (by simpa using hs), g.data.diag v]

lemma mixed_zero (g : Rank.Clifford G) {e f c d : E} {m : ℝ}
    (bound : Bound (G e) (G f) (G c) (G d) m)
    (perp : ⟪e, c⟫ = 0) (pos : 0 < 1 - ⟪f, f⟫)
    (balance : 2 * (1 + ⟪e, f⟫) * ⟪c, c⟫ = 1 - ⟪f, f⟫)
    (v y : H) (hv : G e v = v) (hy : G e y = -y) :
    ⟪y, triple (G c) (G f) (G d) v⟫ = 0 := by
  let r := 1 - ⟪f, f⟫
  let x := r⁻¹ • (G c y + G f (G c y))
  let z := r⁻¹ • (G c v - G f (G c v))
  have ex : x - G f x = G c y := by
    unfold x
    rw [map_smul, map_add, square g, ← smul_sub, add_comm (G f (G c y)), add_sub_add_right_eq_sub,
      ← one_smul ℝ (G c y), smul_smul, mul_one, ← sub_smul, smul_smul,
      inv_mul_cancel₀ pos.ne', one_smul]
  have ez : z + G f z = G c v := by
    unfold z
    rw [map_smul, map_sub, square g, ← smul_add, sub_add_sub_cancel,
      ← one_smul ℝ (G c v), smul_smul, mul_one, ← sub_smul, smul_smul,
      inv_mul_cancel₀ pos.ne', one_smul]
  have eq : 2 * (⟪x, G c y⟫ + ⟪z, G c v⟫) = ⟪v, v⟫ + ⟪y, y⟫ := by
    have cv := cost g f perp (v := v) (s := 1) (by simpa using hv) (by norm_num)
    have cy := cost g f perp (v := y) (s := -1) (by simpa using hy) (by norm_num)
    simp only [x, z, real_inner_smul_left, inner_add_left, inner_sub_left, cv, cy,
      g.data.diag v c c, g.data.diag y c c, ← mul_add]
    unfold r
    field_simp
    linarith only [congrArg (fun a => a * (⟪v, v⟫ + ⟪y, y⟫)) balance]
  have h := stationary bound hv hy ex ez eq
  simp only [x, z, real_inner_smul_left, inner_add_left, inner_sub_left, ← mul_add] at h
  have hh := (mul_eq_zero.mp h).resolve_left (inv_ne_zero pos.ne')
  have orth := g.sym e y v
  rw [hv, hy, inner_neg_left] at orth
  have a := g.exchange y v c d
  rw [real_inner_comm (G c v) (G d y)] at a
  rw [tri, inner_sub_right, ← g.sym c, ← g.sym d y, ← g.sym f (G c y),
    real_inner_comm (G f (G c v)) (G d y)]
  have yo : ⟪y, v⟫ = 0 := by linarith
  rw [yo, mul_zero] at a
  linarith only [hh, a]

theorem impossible (g : Rank.Clifford G) (w : H) (hw : ⟪w, w⟫ = 1)
    {e f c d : E} (free : Free e f c d) {m : ℝ}
    (bound : Bound (G e) (G f) (G c) (G d) m)
    (unit : ⟪e, e⟫ = 1) (perp : ⟪e, c⟫ = 0) (pos : 0 < 1 - ⟪f, f⟫)
    (balance : 2 * (1 + ⟪e, f⟫) * ⟪c, c⟫ = 1 - ⟪f, f⟫) : False :=
  nonzero g w hw free (commute _ _ (fun v => by rw [square g, unit, one_smul])
    (g.sym e) (skew g c f d) (mixed_zero g bound perp pos balance))

end CHSH.Quantum.Tilt
