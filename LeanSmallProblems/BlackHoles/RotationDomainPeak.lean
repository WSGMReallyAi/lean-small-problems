module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # A nondegenerate well including extremal horizon separation zero -/
@[expose] public section
noncomputable section
namespace RotationDomainPeak

def poly (d e f g i j k x : ℝ) :=
  d + e * x + f * x ^ 2 + g * x ^ 3 + i * x ^ 4 + j * x ^ 5 + k * x ^ 6

def slope (e f g i j k x : ℝ) :=
  e + 2 * f * x + 3 * g * x ^ 2 + 4 * i * x ^ 3 + 5 * j * x ^ 4 + 6 * k * x ^ 5

def peak (h d e f g i j k x : ℝ) :=
  h * d / x ^ 2 + 2 * d / x + e - h * f - 2 * h * g * x - (g + 3 * h * i) * x ^ 2 -
    (2 * i + 4 * h * j) * x ^ 3 - (3 * j + 5 * h * k) * x ^ 4 - 4 * k * x ^ 5

theorem coeff (h d e f g i j k x : ℝ) (hx : 0 < x) :
    (2 * x + h) * poly d e f g i j k x - x * (x + h) * slope e f g i j k x =
      x ^ 2 * peak h d e f g i j k x := by
  unfold peak poly slope
  field_simp
  ring

theorem expansion (r a M q x : ℝ) :
    (r + x) ^ 6 + a ^ 2 * (r + x) ^ 4 + 2 * M * a ^ 2 * (r + x) ^ 3 - a ^ 2 * q ^ 2 * (r + x) ^ 2 =
    poly (r ^ 6 + a ^ 2 * r ^ 4 + 2 * M * a ^ 2 * r ^ 3 - a ^ 2 * q ^ 2 * r ^ 2)
      (6 * r ^ 5 + 4 * a ^ 2 * r ^ 3 + 6 * M * a ^ 2 * r ^ 2 - 2 * a ^ 2 * q ^ 2 * r)
      (15 * r ^ 4 + 6 * a ^ 2 * r ^ 2 + 6 * M * a ^ 2 * r - a ^ 2 * q ^ 2)
      (20 * r ^ 3 + 4 * a ^ 2 * r + 2 * M * a ^ 2) (15 * r ^ 2 + a ^ 2) (6 * r) 1 x := by
  unfold poly
  ring

theorem falling {h d e f g i j k x : ℝ} (hh : 0 ≤ h) (hd : 0 < d)
    (hg : 0 ≤ g) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hx : 0 < x) :
    deriv (peak h d e f g i j k) x < 0 := by
  let r := 2 * h * d / x ^ 3 + 2 * d / x ^ 2 + 2 * h * g + 2 * (g + 3 * h * i) * x +
    3 * (2 * i + 4 * h * j) * x ^ 2 + 4 * (3 * j + 5 * h * k) * x ^ 3 + 20 * k * x ^ 4
  have he : HasDerivAt (peak h d e f g i j k) (-r) x := by
    unfold peak r
    have z := hasDerivAt_id' x
    have y := fun c : ℝ => hasDerivAt_const x c
    have a := ((((((((y (h * d)).div (z.pow 2) (pow_ne_zero 2 hx.ne')).add
      ((y (2 * d)).div z hx.ne')).add_const e).sub_const (h * f)).sub
      (z.const_mul (2 * h * g))).sub ((z.pow 2).const_mul (g + 3 * h * i))).sub
      ((z.pow 3).const_mul (2 * i + 4 * h * j))).sub ((z.pow 4).const_mul (3 * j + 5 * h * k))
    convert a.sub ((z.pow 5).const_mul (4 * k)) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
    field_simp
    ring
  rw [he.deriv]
  exact neg_neg_of_pos (by unfold r; positivity)

theorem latitude {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    (r ^ 4 - 6 * r ^ 2 * z + z ^ 2) / (r ^ 2 + z) ^ 3 < 1 / r ^ 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 < 9 * r ^ 4 * z + 2 * r ^ 2 * z ^ 2 + z ^ 3 by positivity]

theorem translate (s w b z : ℝ) :
    (s * w + z) ^ 2 - s ^ 2 * w ^ 2 + b = s * (2 * w * z) + (z ^ 2 + b) := by ring

end RotationDomainPeak
