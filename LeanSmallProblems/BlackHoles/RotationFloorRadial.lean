module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! # Hamiltonian truncation, quadratic radial coordinate and the stationary flow -/
@[expose] public section
noncomputable section
namespace RotationFloorRadial

theorem truncate {M R m N : ℝ} (hm : m ≤ R) (hn : N ≤ 1) :
    M + N * (R - m) ≤ M + (R - m) := by
  linarith [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hm)]

theorem shellGap {E M R m N : ℝ} (hn : 0 < N) (hn' : N ≤ 1)
    (he : M < E) (hc : E ≤ M + N * (R - m)) : E - M ≤ R - m := by
  have hv : m ≤ R := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hn (sub_neg.mpr h)]
  linarith [truncate (M := M) hv hn']

/-- B = 1 - φ / R², a = R |T'|² / 4, v = R - m, N' = aN. -/
theorem deltaFirst (N R v a B : ℝ) :
    2 * N * (a * N) * R * v + N ^ 2 * v + N ^ 2 * R * (B - a * v) =
      N * (N * ((1 + a * R) * v + R * B)) := by ring

theorem scalarContraction {R v a B da K J D : ℝ}
    (ha : a = R * K / 4) (hd : da = K / 4 + R * J / 2)
    (hs : D = R / 2 * (R * v * J + (v + R * B) * K)) :
    (a + R * da) * v + 2 * a * R * B = D := by rw [ha,hd,hs]; ring

theorem deltaSecond {R v a B da dB D : ℝ}
    (hs : (a + R * da) * v + 2 * a * R * B = D) (hb : R * dB = 2 * (1 - B) - D) :
    a * ((1 + a * R) * v + R * B) + (da * R + a) * v + (1 + a * R) * (B - a * v) +
      B + R * dB = 2 := by
  linarith only [hs,hb]

theorem energy {N R v a B t h L : ℝ}
    (ht : t = L - 2 * N * v) (hl : L = N * ((1 + a * R) * v + R * B))
    (hh : L ^ 2 = h ^ 2 + 4 * N ^ 2 * R * v) :
    t ^ 2 + 4 * N ^ 2 * R * v ^ 2 * a - 4 * N ^ 2 * R * v * (1 - B) = h ^ 2 := by
  rw [ht,hl]
  rw [hl] at hh
  linarith only [hh]

theorem flow {u z2 grad du dz2 dφ : ℝ}
    (hu : du = -z2 / 2) (hz : dz2 = u * z2 + 4 * grad) (hf : dφ = grad) :
    2 * u * du + dz2 - 4 * dφ = 0 := by rw [hu,hz,hf]; ring

theorem singleWell {b db h dM : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hf : b * dM = -h * db) : dM ≤ 0 ↔ 0 ≤ db := by
  constructor
  · intro hm
    by_contra! hd
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le hm, mul_neg_of_pos_of_neg hh hd]
  · intro hd
    by_contra! hm
    linarith [mul_pos hb hm, mul_nonneg hh.le hd]

end RotationFloorRadial
