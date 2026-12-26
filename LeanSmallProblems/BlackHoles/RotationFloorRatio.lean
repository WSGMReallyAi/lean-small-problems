module
public import LeanSmallProblems.BlackHoles.RotationFloorSmooth
public import Mathlib.Tactic

/-! # Prescribing the local loss independently at a short step
The height d is chosen after fixing the prefix and the desired ratio.
The transfer at the long end can be approximated by smoothing.
-/
@[expose] public section
noncomputable section
namespace RotationFloorRatio
open Set Real

theorem chord {r L : ℝ} (pr : 0 ≤ r) (pl : 0 ≤ L) :
    sin (L + arcsin r) ≤ r + L * √(1 - r ^ 2) := by
  by_cases h : r ≤ 1
  · rw [sin_add, sin_arcsin (by linarith) h, cos_arcsin]
    nlinarith only [mul_le_mul_of_nonneg_right (sin_le pl) (sqrt_nonneg (1 - r ^ 2)),
      mul_le_mul_of_nonneg_right (cos_le_one L) pr]
  · nlinarith [sin_le_one (L + arcsin r), mul_nonneg pl (sqrt_nonneg (1 - r ^ 2))]

theorem left {r ρ L : ℝ} (pr : 0 ≤ r) (hr : r < 1) (loss : ρ < 1)
    (len : L = (1 - ρ) / 4 * √(1 - r ^ 2)) :
    sin (L + arcsin r) < 1 - ρ * (1 - r) := by
  have p : 0 ≤ L := by rw [len]; have := sub_pos.mpr loss; positivity
  apply lt_of_le_of_lt (chord pr p)
  rw [len, mul_assoc, ← sq, sq_sqrt (by nlinarith)]
  nlinarith only [mul_pos (sub_pos.mpr loss) (sub_pos.mpr hr),
    mul_nonneg (sub_nonneg.mpr loss.le) (sq_nonneg (1 - r))]

theorem fit {δ β ρ K L : ℝ} (pd : 0 ≤ δ) (pb : 1 / 2 ≤ β)
    (loss : ρ < 1) (choice : K * (1 - ρ) = 8)
    (len : (1 - ρ) / 4 * √δ ≤ L) :
    δ ≤ β * K ^ 2 * L ^ 2 := by
  have pk : 0 < K := by nlinarith
  have h : 2 * √δ ≤ K * L := by
    nlinarith only [mul_le_mul_of_nonneg_left len pk.le,
      congrArg (fun x => x * √δ) choice]
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, sq_sqrt pd] at h'
  nlinarith only [pd, h', mul_le_mul_of_nonneg_right pb (sq_nonneg (K * L))]

/-- A transfer function with the straight-chord upper bound and
sufficient accuracy at the long end hits any interior ratio. -/
theorem prescribe {P : ℝ → ℝ} {r ρ a b : ℝ}
    (pr : 0 ≤ r) (hr : r < 1) (pos : 0 < ρ) (loss : ρ < 1)
    (len : a = (1 - ρ) / 4 * √(1 - r ^ 2)) (ab : a ≤ b)
    (cont : ContinuousOn P (Icc a b))
    (upper : P a ≤ sin (a + arcsin r)) (accurate : 1 - P b < ρ * (1 - r)) :
    ∃ L ∈ Icc a b, P L < 1 ∧ r < P L ∧ (1 - P L) / (1 - r) = ρ := by
  have h := upper.trans_lt (left pr hr loss len)
  obtain ⟨L, hL, eq⟩ := intermediate_value_Icc ab cont
    (show 1 - ρ * (1 - r) ∈ Icc (P a) (P b) from ⟨h.le, by linarith⟩)
  rw [mem_Icc] at hL
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [div_eq_iff (sub_pos.mpr hr).ne']
    linarith

/-- At a fixed prefix the true gap can be specified instead of the
height loss, keeping the prescribed ratio. -/
theorem prescribeGap {G : ℝ → ℝ} {ρ d g : ℝ}
    (pd : 0 < d) (hd : d < 1) (pos : 0 < ρ) (loss : ρ < 1)
    (inc : StrictMonoOn G (Icc 0 1)) (cont : ContinuousOn G (Icc 0 1))
    (pg : 0 < g) (small : g ≤ G 1 - G (1 - ρ * d)) :
    ∃! t, t ∈ Ioc 0 d ∧ G 1 - G (1 - ρ * t) = g := by
  have into : MapsTo (fun t => 1 - ρ * t) (Icc 0 d) (Icc 0 1) := by
    intro t ht
    obtain ⟨a,b⟩ := ht
    constructor <;> dsimp <;> nlinarith
  have c : ContinuousOn (fun t => G 1 - G (1 - ρ * t)) (Icc 0 d) :=
    continuousOn_const.sub (cont.comp (by fun_prop) into)
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc pd.le c
    (show g ∈ Icc (G 1 - G (1 - ρ * 0)) (G 1 - G (1 - ρ * d)) from
      ⟨by simpa using pg.le, small⟩)
  refine ⟨t, ⟨⟨ht.1.lt_of_ne ?_, ht.2⟩, eq⟩, ?_⟩
  · rintro rfl
    simp at eq
    linarith
  · rintro y ⟨hy,ey⟩
    have k := inc.injOn (into (Ioc_subset_Icc_self hy)) (into ht)
      (show G (1 - ρ * y) = G (1 - ρ * t) by linarith)
    dsimp at k
    nlinarith

end RotationFloorRatio
