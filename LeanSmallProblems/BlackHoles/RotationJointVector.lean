module
public import LeanSmallProblems.BlackHoles.RotationJointLog

/-! # One shared central correction for a vector of electric and magnetic fields

All contractions are real numbers. The two Gram contractions Dp and Dq are
∑ᵢⱼ Gᵢⱼ xᵢ² pⱼ² and ∑ᵢⱼ Gᵢⱼ xᵢ² qⱼ², respectively. Uppercase X denotes
the vector with components xᵢ Aᵢ. We use pp and qq for squared norms.
-/
@[expose] public section
noncomputable section
namespace RotationJointVector

structure Jet where
  xx : ℝ
  xp : ℝ
  xq : ℝ
  xX : ℝ
  XX : ℝ
  pX : ℝ
  Xq : ℝ
  pq : ℝ
  Dp : ℝ
  Dq : ℝ
  u : ℝ
  T : ℝ

def W (a r : ℝ) (j : Jet) := 1 + a * (j.xx + r * j.u ^ 2)

def first (a r z : ℝ) (j : Jet) :=
  2 * a * (j.xp - j.xX + r * j.u * (z - 2 * j.xq - j.T))

def second (a r pp qq z : ℝ) (j : Jet) :=
  2 * a * ((pp - 2 * j.pX + j.XX) + j.XX + j.xx * (pp + qq + 2 * z ^ 2) +
    j.Dp - j.Dq + 2 * z * j.xq) +
  2 * a * r * ((z - 2 * j.xq - j.T) ^ 2 + j.T ^ 2 +
    2 * j.u ^ 2 * (pp + qq + 2 * z ^ 2) +
    j.u * (4 * j.Xq + 4 * z * j.xp - 2 * j.pq))

def lap (a r pp qq z : ℝ) (j : Jet) :=
  second a r pp qq z j / W a r j - (first a r z j / W a r j) ^ 2

def ell (r z : ℝ) (j : Jet) := j.xp + r * j.u * z
def N (z : ℝ) (j : Jet) := -z + 2 * j.xq + 2 * j.T

/-- The inner product with M = p − 2X − 2ru q. -/
def xM (r : ℝ) (j : Jet) := j.xp - 2 * j.xX - 2 * r * j.u * j.xq

/-- The squared norm of M. -/
def MM (r pp qq : ℝ) (j : Jet) :=
  pp + 4 * j.XX + 4 * r ^ 2 * j.u ^ 2 * qq - 4 * j.pX -
    4 * r * j.u * j.pq + 8 * r * j.u * j.Xq

def P (a pp : ℝ) (j : Jet) :=
  (2 - a) * j.xx * pp + 2 * j.Dp - a * j.xp ^ 2

def Q (a r qq : ℝ) (j : Jet) :=
  (2 + a) * j.xx * qq - 2 * j.Dq + 4 * r * j.xq ^ 2

/-- Squared norm of q − 2(r−1)Zx. -/
def shiftQ (r qq z : ℝ) (j : Jet) :=
  qq - 4 * (r - 1) * z * j.xq + 4 * (r - 1) ^ 2 * z ^ 2 * j.xx

def remQ (a r pp qq z : ℝ) (j : Jet) :=
  P a pp j + Q a r qq j +
  r * (4 - a) * (j.u ^ 2 * pp + 2 * j.u * z * j.xp + z ^ 2 * j.xx) +
  shiftQ r qq z j + r * (4 + a - 4 * r) * (j.u ^ 2 * qq + j.xx * z ^ 2) +
  r * (1 + (8 - a * r) * j.u ^ 2) * z ^ 2

theorem derivatives (a r pp qq z : ℝ) (j : Jet) :
    first a r z j = a * (ell r z j + xM r j - r * j.u * N z j) ∧
    second a r pp qq z j =
      a * (W a r j * (pp - qq) + remQ a r pp qq z j +
        (a * ell r z j ^ 2 + MM r pp qq j + r * N z j ^ 2)) := by
  simp only [first, second, ell, xM, MM, N, W, remQ, P, Q, shiftQ]
  constructor <;> ring

theorem gram_nonneg {xx mm xm : ℝ} (hx : 0 ≤ xx) (hm : 0 ≤ mm)
    (h : xm ^ 2 ≤ xx * mm) (s t : ℝ) :
    0 ≤ s ^ 2 * xx + 2 * s * t * xm + t ^ 2 * mm := by
  rcases hx.eq_or_lt with h0 | h0
  · have he : xm = 0 := by rw [← h0] at h; nlinarith
    rw [he, ← h0]
    simpa using mul_nonneg (sq_nonneg t) hm
  apply nonneg_of_mul_nonneg_left _ h0
  linarith only [sq_nonneg (s * xx + t * xm), mul_le_mul_of_nonneg_left h (sq_nonneg t)]

theorem cauchy {a r xx mm xm : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hx : 0 ≤ xx) (hm : 0 ≤ mm) (h : xm ^ 2 ≤ xx * mm) (l n u : ℝ) :
    a * (l + xm - r * u * n) ^ 2 ≤
      (1 + a * (xx + r * u ^ 2)) * (a * l ^ 2 + mm + r * n ^ 2) := by
  linarith only [gram_nonneg hx hm h (-a * l) 1, mul_nonneg hr (sq_nonneg (n + a * u * l)),
    mul_le_mul_of_nonneg_left h ha, mul_nonneg (mul_nonneg ha hr) (gram_nonneg hx hm h n u)]

theorem log_bound {a r w l m n u mm : ℝ} (ha : 0 ≤ a) (hw : 0 < w)
    (h : a * (l + m - r * u * n) ^ 2 ≤ w * (a * l ^ 2 + mm + r * n ^ 2)) (b d : ℝ) :
    a * b + a * d / w ≤
      a * (w * b + d + (a * l ^ 2 + mm + r * n ^ 2)) / w -
        (a * (l + m - r * u * n) / w) ^ 2 := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h ha]

theorem lower {a r pp qq : ℝ} {j : Jet} (ha : 0 ≤ a) (hr : 0 ≤ r) (hx : 0 ≤ j.xx)
    (hm : 0 ≤ MM r pp qq j) (h : xM r j ^ 2 ≤ j.xx * MM r pp qq j) (z : ℝ) :
    a * (pp - qq) + a * remQ a r pp qq z j / W a r j ≤ lap a r pp qq z j := by
  have hw : 0 < W a r j := by unfold W; positivity
  obtain ⟨h₁, h₂⟩ := derivatives a r pp qq z j
  unfold lap
  rw [h₁, h₂]
  exact log_bound ha hw (cauchy ha hr hx hm h (ell r z j) (N z j) j.u) _ _

/-- The scalar Gram inequalities used below hold for actual vectors by Cauchy.
Only P and Q impose extra restrictions on the coupling matrix. -/
structure Admissible (a r pp qq : ℝ) (j : Jet) : Prop where
  xx : 0 ≤ j.xx
  xp : j.xp ^ 2 ≤ j.xx * pp
  xq : j.xq ^ 2 ≤ j.xx * qq
  mm : 0 ≤ MM r pp qq j
  xm : xM r j ^ 2 ≤ j.xx * MM r pp qq j
  electric : 0 ≤ P a pp j
  magnetic : 0 ≤ Q a r qq j

theorem shift_nonneg {qq : ℝ} {j : Jet} (hq : 0 ≤ qq) (hx : 0 ≤ j.xx)
    (h : j.xq ^ 2 ≤ j.xx * qq) (r z : ℝ) : 0 ≤ shiftQ r qq z j := by
  unfold shiftQ
  linarith only [gram_nonneg hx hq h (-2 * (r - 1) * z) 1]

theorem remainder {a r pp qq : ℝ} {j : Jet} (hr : 0 ≤ r) (ha : a ≤ 4)
    (har : 4 * r ≤ 4 + a) (hp : 0 ≤ pp) (hq : 0 ≤ qq) (h : Admissible a r pp qq j)
    (z : ℝ) : shiftQ r qq z j + r * z ^ 2 ≤ remQ a r pp qq z j := by
  have h8 : 0 ≤ 8 - a * r := by linarith only [mul_le_mul_of_nonneg_right ha hr, har, ha]
  have hv : 0 ≤ j.u ^ 2 * pp + 2 * j.u * z * j.xp + z ^ 2 * j.xx := by
    linarith only [gram_nonneg h.xx hp h.xp z j.u]
  have hw : 0 ≤ j.u ^ 2 * qq + j.xx * z ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) hq) (mul_nonneg h.xx (sq_nonneg _))
  unfold remQ
  linarith only [h.electric, h.magnetic, mul_nonneg (mul_nonneg hr (sub_nonneg.mpr ha)) hv,
    mul_nonneg (mul_nonneg hr (sub_nonneg.mpr har)) hw,
    mul_nonneg (mul_nonneg hr h8) (mul_nonneg (sq_nonneg j.u) (sq_nonneg z))]

theorem baseline {a r pp qq : ℝ} {j : Jet} (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : a ≤ 4)
    (har : 4 * r ≤ 4 + a) (hp : 0 ≤ pp) (hq : 0 ≤ qq) (h : Admissible a r pp qq j)
    (z : ℝ) : a * (shiftQ r qq z j + r * z ^ 2) / W a r j ≤
      lap a r pp qq z j - a * (pp - qq) := by
  have hx := h.xx
  have hw : 0 < W a r j := by unfold W; positivity
  refine le_trans ?_ (le_sub_iff_add_le'.mpr (lower ha hr hx h.mm h.xm z))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (remainder hr hu har hp hq h z) ha) hw.le

/-- The electric and magnetic baselines cancel with opposite central derivatives. -/
theorem paired {a r pp qq : ℝ} {j k : Jet} (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : a ≤ 4)
    (har : 4 * r ≤ 4 + a) (hp : 0 ≤ pp) (hq : 0 ≤ qq)
    (h : Admissible a r pp qq j) (g : Admissible a r qq pp k) (z : ℝ) :
    a * (shiftQ r qq z j + r * z ^ 2) / W a r j +
    a * (shiftQ r pp (-z) k + r * (-z) ^ 2) / W a r k ≤
      lap a r pp qq z j + lap a r qq pp (-z) k := by
  linarith only [baseline ha hr hu har hp hq h z, baseline ha hr hu har hq hp g (-z)]

theorem paired_nonneg {a r pp qq : ℝ} {j k : Jet} (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : a ≤ 4)
    (har : 4 * r ≤ 4 + a) (hp : 0 ≤ pp) (hq : 0 ≤ qq)
    (h : Admissible a r pp qq j) (g : Admissible a r qq pp k) (z : ℝ) :
    0 ≤ lap a r pp qq z j + lap a r qq pp (-z) k := by
  apply le_trans _ (paired ha hr hu har hp hq h g z)
  have hx := h.xx
  have hy := g.xx
  have hs := shift_nonneg hq hx h.xq r z
  have ht := shift_nonneg hp hy g.xq r (-z)
  unfold W
  positivity

/-- On a bounded chart, recover the unshifted energy even when 4r = 4+a. -/
theorem local_control {a r pp qq B D : ℝ} {j : Jet} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hq : 0 ≤ qq) (h : Admissible a r pp qq j) (hb : j.xx ≤ B) (hd : W a r j ≤ D)
    (z : ℝ) :
    a * (qq + z ^ 2) ≤ (2 + 8 * (r - 1) ^ 2 * B) * D *
      (a * (shiftQ r qq z j + r * z ^ 2) / W a r j) := by
  have hx := h.xx
  have hB := hx.trans hb
  have hr' : 0 ≤ r := by linarith
  have hw : 0 < W a r j := by unfold W; positivity
  have hs := shift_nonneg hq hx h.xq r z
  have hf : qq ≤ 2 * shiftQ r qq z j + 8 * (r - 1) ^ 2 * B * z ^ 2 := by
    unfold shiftQ
    linarith only [gram_nonneg hx hq h.xq (-4 * (r - 1) * z) 1,
      mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg (r - 1)) (sq_nonneg z))]
  let c := 2 + 8 * (r - 1) ^ 2 * B
  have hc : 2 ≤ c := by unfold c; exact le_add_of_nonneg_right (by positivity)
  have hc' : 0 ≤ c := by linarith
  have hcz : qq + z ^ 2 ≤ c * (shiftQ r qq z j + r * z ^ 2) := by
    have hcq : qq ≤ 2 * shiftQ r qq z j + (c - 2) * z ^ 2 := by
      unfold c
      linarith only [hf]
    linarith only [hcq, mul_le_mul_of_nonneg_right hc hs, sq_nonneg z,
      mul_le_mul_of_nonneg_left hr (mul_nonneg hc' (sq_nonneg z))]
  calc
    _ ≤ a * (c * (shiftQ r qq z j + r * z ^ 2)) := mul_le_mul_of_nonneg_left hcz ha
    _ = c * W a r j * (a * (shiftQ r qq z j + r * z ^ 2) / W a r j) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc') (by positivity)

theorem paired_coercive {a r pp qq B D : ℝ} {j k : Jet} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hu : a ≤ 4) (har : 4 * r ≤ 4 + a) (hp : 0 ≤ pp) (hq : 0 ≤ qq)
    (h : Admissible a r pp qq j) (g : Admissible a r qq pp k)
    (hb : j.xx ≤ B) (hb' : k.xx ≤ B) (hd : W a r j ≤ D) (hd' : W a r k ≤ D)
    (z : ℝ) :
    a * (pp + qq + 2 * z ^ 2) ≤ (2 + 8 * (r - 1) ^ 2 * B) * D *
      (lap a r pp qq z j + lap a r qq pp (-z) k) := by
  have hx := h.xx
  have hB := hx.trans hb
  have hr' : 0 ≤ r := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by unfold W; positivity) hd
  apply le_trans _ (mul_le_mul_of_nonneg_left (paired ha hr' hu har hp hq h g z)
    (show 0 ≤ (2 + 8 * (r - 1) ^ 2 * B) * D by positivity))
  linarith only [local_control ha hr hq h hb hd z, local_control ha hr hp g hb' hd' (-z)]

end RotationJointVector
