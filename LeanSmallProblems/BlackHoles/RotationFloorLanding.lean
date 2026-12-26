module
public import LeanSmallProblems.BlackHoles.RotationFloorGate
public import LeanSmallProblems.BlackHoles.RotationFloorTrace

/-! # Exclusion in a short descending interval
The positive lower bound on the radial speed can be taken arbitrarily
large for a fixed prefix if the next drop is sufficiently small.
-/
@[expose] public section
noncomputable section
namespace RotationFloorLanding
open Set

theorem slow {p q k a K κ z : ℝ} (big : 0 < K) (pq : 0 ≤ q)
    (flat : 8 * K * q ≤ κ * z)
    (low : a * k ^ 2 ≤ 1) (cone : p ^ 2 ≤ (1 + a * k ^ 2) * q ^ 2) :
    4 * K * p ≤ κ * z := by
  have h : p ≤ 2 * q := by nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg q)]
  nlinarith

theorem scaled {D β L K A w : ℝ} (pd : 0 < D) (pb : 0 < β) (pl : 0 < L)
    (fit : D ≤ β * K ^ 2 * L ^ 2) :
    (D / β * (2 * w) / L) ^ 2 ≤
      4 * K ^ 2 * (D / β * A - D / β * (A - w ^ 2)) := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left fit (sq_nonneg w),
    mul_le_mul_of_nonneg_left fit (show 0 ≤ D * w ^ 2 by positivity)]

/-- If the trial orbit stops, it must have had small initial speed. -/
theorem stopping {J u p : ℝ → ℝ} {L δ : ℝ} (len : 0 ≤ L)
    (cj : ContinuousOn J (Icc 0 L))
    (pos : ∀ x ∈ Ico 0 L, 0 ≤ u x ∧ 0 ≤ p x)
    (dj : ∀ x ∈ Ico 0 L, HasDerivAt J (2 * u x * p x) x)
    (start : J 0 = p 0 ^ 2) (halt : J L ≤ δ) : p 0 ≤ √δ := by
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L) cj
    (f' := fun x => 2 * u x * p x)
    (by rw [interior_Icc]; exact fun x hx =>
      (dj x (Ioo_subset_Ico_self hx)).hasDerivWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      obtain ⟨pu, pp⟩ := pos x (Ioo_subset_Ico_self hx)
      positivity) (left_mem_Icc.mpr len) (right_mem_Icc.mpr len) len
  rw [start] at m
  have v := Real.sqrt_le_sqrt (m.trans halt)
  rw [Real.sqrt_sq_eq_abs] at v
  exact (le_abs_self _).trans v

/-- Join a threshold supplied by crossing with the local comparison.
k is the value of hB/C at entry. L is the hypothesized stopping point. -/
theorem exclude {J u p f A v : ℝ → ℝ} {L δ K k : ℝ} (len : 0 ≤ L)
    (big : 0 < K) (crossing : p 0 ≤ √δ → K < k)
    (cj : ContinuousOn J (Icc 0 L)) (ca : ContinuousOn A (Icc 0 L))
    (pos : ∀ x ∈ Ico 0 L, 0 ≤ u x ∧ 0 ≤ p x)
    (radial : ∀ x ∈ Ico 0 L, k ≤ u x)
    (shell : ∀ x ∈ Ico 0 L, p x ^ 2 = J x - f x)
    (dj : ∀ x ∈ Ico 0 L, HasDerivAt J (2 * u x * p x) x)
    (da : ∀ x ∈ Ico 0 L, HasDerivAt A (v x) x)
    (cert : ∀ x ∈ Ico 0 L, v x ^ 2 ≤ 4 * K ^ 2 * (A x - f x))
    (start : J 0 = p 0 ^ 2) (enter : A 0 < J 0)
    (halt : J L ≤ δ) (endpt : J L ≤ A L) : False := by
  have high := crossing (stopping len cj pos dj start halt)
  let c := J 0 - A 0
  have h := RotationFloorStair.noDown (f := fun x => J x - A x - c) len
    ((cj.sub ca).sub continuousOn_const) (by simp [c]) (by
      intro x hx eq
      have gt : A x < J x := by dsimp [c] at eq; linarith
      have pp := (pos x hx).2
      have s : v x < 2 * K * p x := by
        have a := mul_lt_mul_of_pos_left (sub_lt_sub_right gt (f x))
          (by positivity : 0 < 4 * K ^ 2)
        rw [← shell x hx] at a
        nlinarith only [cert x hx, a, show 0 ≤ K * p x by positivity]
      have t : 0 < 2 * u x * p x - v x := by
        nlinarith only [s, mul_le_mul_of_nonneg_right (high.le.trans (radial x hx)) pp]
      exact ⟨_, t, ((dj x hx).sub (da x hx)).sub_const c⟩)
  dsimp [c] at h
  linarith

end RotationFloorLanding
