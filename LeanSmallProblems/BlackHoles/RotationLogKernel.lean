module
public import LeanSmallProblems.BlackHoles.RotationPole
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Elementary evaluation and the equatorial logarithmic coefficient -/
@[expose] public section
noncomputable section
namespace RotationLogKernel
open Complex

variable {A B C w s : ℂ}

def primitive (A B w s : ℂ) :=
  2 / w * (log (2 * A + (B + w) * s) - log (2 * A + (B - w) * s))

theorem primitive_deriv (hw : w ≠ 0) (hd : w ^ 2 = B ^ 2 - 4 * A * C)
    (hp : 2 * A + (B + w) * s ∈ slitPlane) (hm : 2 * A + (B - w) * s ∈ slitPlane)
    (hq : A + B * s + C * s ^ 2 ≠ 0) :
    HasDerivAt (primitive A B w) (2 / (A + B * s + C * s ^ 2)) s := by
  have p := (((hasDerivAt_id' s).const_mul (B + w)).const_add (2 * A)).clog hp
  have m := (((hasDerivAt_id' s).const_mul (B - w)).const_add (2 * A)).clog hm
  have hn := slitPlane_ne_zero hp
  have ht := slitPlane_ne_zero hm
  convert (p.sub m).const_mul (2 / w) using 1 <;> try rfl
  rw [div_sub_div _ _ hn ht, div_mul_div_comm,
    div_eq_div_iff hq (mul_ne_zero hw (mul_ne_zero hn ht))]
  linear_combination -2 * w * s ^ 2 * hd

theorem confluent (hd : B ^ 2 = 4 * A * C) (hp : 2 * A + B * s ≠ 0)
    (hq : A + B * s + C * s ^ 2 ≠ 0) :
    HasDerivAt (fun t => 4 * t / (2 * A + B * t)) (2 / (A + B * s + C * s ^ 2)) s := by
  have h := ((hasDerivAt_id' s).const_mul 4).div
    (((hasDerivAt_id' s).const_mul B).const_add (2 * A)) hp
  convert h using 1
  rw [div_eq_div_iff hq (pow_ne_zero 2 hp)]
  linear_combination 2 * s ^ 2 * hd

theorem closed_deriv {H W : ℂ → ℂ} {k u v : ℂ}
    (hh : HasDerivAt H u k) (hw : HasDerivAt W v k) (hn : W k ≠ 0)
    (hp : H k + W k ∈ slitPlane) (hm : H k - W k ∈ slitPlane) :
    HasDerivAt (fun t => 2 / W t * (log (H t + W t) - log (H t - W t)))
      (4 * (H k * v - u * W k) / (W k * ((H k + W k) * (H k - W k))) -
        v / W k * (2 / W k * (log (H k + W k) - log (H k - W k)))) k := by
  have h := ((hasDerivAt_const k (2 : ℂ)).div hw hn).mul
    (((hh.add hw).clog hp).sub ((hh.sub hw).clog hm))
  have ha := slitPlane_ne_zero hp
  have hb := slitPlane_ne_zero hm
  convert h using 1
  simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

/-- Uniform separation from the pole on the physical exterior. -/
theorem separated {a d q t x y l : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : y ^ 2 ≤ 1) (hx : d ≤ x)
    (hl : 0 ≤ l) (he : l ^ 2 = d ^ 2 + (2 * a ^ 2 + q) * t - a ^ 2 * t ^ 2) :
    0 < l ∧ (a * t * y) ^ 2 < (x + l) ^ 2 := by
  have h1 : 0 < l ^ 2 - (a * t) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg ht (sub_nonneg.mpr ht')),
      mul_nonneg hq ht, sq_pos_of_pos hd]
  have h2 : 0 < l := by nlinarith [sq_nonneg (a * t)]
  refine ⟨h2, ?_⟩
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (a * t)), mul_pos (hd.trans_le hx) h2]

theorem rationalize (x d a K y s : ℂ) :
    let T := s * (2 * d + K * s)
    let L := d + K * s - d * a ^ 2 * s ^ 2
    let N := 1 + a ^ 2 * s ^ 2
    L ^ 2 = d ^ 2 * N ^ 2 + K * T * N - a ^ 2 * T ^ 2 ∧
    x * N + L + I * a * T * y =
      x + d + (K + 2 * I * a * d * y) * s +
        (a ^ 2 * (x - d) + I * a * K * y) * s ^ 2 := by
  dsimp
  constructor <;> ring

theorem discriminant (x d a K y : ℂ) :
    (K + 2 * I * a * d * y) ^ 2 - 4 * (x + d) * (a ^ 2 * (x - d) + I * a * K * y) =
      (K - 2 * I * a * x * y) ^ 2 - 4 * a ^ 2 * (1 - y ^ 2) * (x ^ 2 - d ^ 2) := by
  linear_combination 4 * a ^ 2 * y ^ 2 * (d ^ 2 - x ^ 2) * I_sq

theorem horizon (d M a y : ℂ) :
    let K := M ^ 2 - d ^ 2 + a ^ 2
    let H := 4 * d * (M + d) + K + 2 * I * a * d * y
    let w := K - 2 * I * a * d * y
    H + w = 2 * ((M + d) ^ 2 + a ^ 2) ∧ H - w = 4 * d * (M + d + I * a * y) := by
  dsimp
  constructor <;> ring

theorem far_field {M d a : ℝ} (hm : 0 < M) (hd : 0 < d)
    (hq : 0 < M ^ 2 - d ^ 2 - a ^ 2) :
    let K := M ^ 2 - d ^ 2 + a ^ 2
    (-1) / M - (M ^ 2 - d ^ 2 - a ^ 2) * ((K + 2 * d ^ 2) / M - 2 * d) /
      (K ^ 2 + 4 * d ^ 2 * a ^ 2) = -2 * (M + d) / ((M + d) ^ 2 + a ^ 2) := by
  dsimp
  have hk : 0 < M ^ 2 - d ^ 2 + a ^ 2 := by nlinarith
  field_simp
  ring

/-- One step of the hierarchy of source powers. Vary either the radial shift
or the angular coefficient along a complex affine line. -/
theorem raise_order (n : ℕ) {z v : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℂ => ((z + t * v) ^ (n + 2))⁻¹)
      (-((n : ℂ) + 2) * v / z ^ (n + 3)) 0 := by
  have h := (((hasDerivAt_id' (0 : ℂ)).mul_const v).const_add z).pow (n + 2)
  have hh := h.fun_inv (by simpa using pow_ne_zero (n + 2) hz)
  convert hh using 1
  simp only [Pi.pow_apply, zero_mul, add_zero, Nat.cast_add, Nat.cast_ofNat,
    show n + 2 - 1 = n + 1 by omega]
  simp only [pow_add]
  field_simp

/-- Variation of the logarithm's coefficient at the inner radial singularity. -/
theorem inner_slope {K d a Q : ℝ} (hk : 0 < K) :
    HasDerivAt (fun x : ℝ => 2 * Q * K / Real.sqrt (K ^ 2 - 4 * a ^ 2 * (x ^ 2 - d ^ 2)) ^ 3)
      (-24 * Q * a ^ 2 * d / K ^ 4) (-d) := by
  have h := (((((hasDerivAt_id' (-d)).pow 2).sub_const (d ^ 2)).const_mul
    (4 * a ^ 2)).const_sub (K ^ 2))
  have he : K ^ 2 - 4 * a ^ 2 * ((-d) ^ 2 - d ^ 2) = K ^ 2 := by ring
  have h1 := h.sqrt (by simpa only [Pi.pow_apply, he] using (pow_ne_zero 2 hk.ne'))
  have h2 := (hasDerivAt_const (-d) (2 * Q * K)).div (h1.pow 3)
    (by simp only [Pi.pow_apply, he, Real.sqrt_sq hk.le]; positivity)
  convert h2 using 1
  simp only [Pi.pow_apply, he, Real.sqrt_sq hk.le]
  field_simp
  ring

end RotationLogKernel
