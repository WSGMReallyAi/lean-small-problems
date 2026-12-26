module
public import LeanSmallProblems.BlackHoles.RotationFloorInverse

/-! # Simultaneous small gaps and prescribed subsequences
The comparison with the saturated transfer gives thresholds independent
of all past choices. See notes/rotation-rate.md.
-/

@[expose] public section
noncomputable section
namespace RotationFloorInsert
open Real Set

/-- Shifting a sine increment to the right up to saturation can only
decrease it. -/
theorem sineIncrement {a b : ℝ} (hb : 0 ≤ b) (ba : b ≤ a) (ha : a ≤ π / 2) :
    1 - sin (π / 2 - a + b) ≤ sin a - sin b := by
  have e : sin (π / 2) - sin (π / 2 - a + b) ≤ sin a - sin b := by
    rw [sin_sub_sin, sin_sub_sin, show π / 2 - (π / 2 - a + b) = a - b by ring]
    refine mul_le_mul_of_nonneg_left (antitoneOn_cos ?_ ?_ ?_) ?_
    · constructor <;> linarith [pi_pos]
    · constructor <;> linarith [pi_pos]
    · linarith
    · exact mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [pi_pos]))
  simpa using e

/-- If the new terminal pair z,x is to the left and no closer than y,1,
the concave prefix preserves the comparison of increments. -/
theorem shift {G : ℝ → ℝ} (inc : MonotoneOn G (Icc 0 1))
    (conc : ConcaveOn ℝ (Icc 0 1) G) {z x y : ℝ}
    (hz : 0 ≤ z) (zx : z ≤ x) (hx : x ≤ 1) (hy : y ≤ 1)
    (gap : 1 - y ≤ x - z) :
    G 1 - G y ≤ G x - G z := by
  by_cases h : z = 1
  · rw [show x = 1 by linarith, show y = 1 by linarith, h]
  have p := sub_pos.mpr ((zx.trans hx).lt_of_ne h)
  have a := div_nonneg (sub_nonneg.mpr zx) p.le
  have b := div_nonneg (sub_nonneg.mpr hx) p.le
  have k : (x - z) / (1 - z) + (1 - x) / (1 - z) = 1 := by field_simp; ring
  have r := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have l : z ∈ Icc (0 : ℝ) 1 := ⟨hz, zx.trans hx⟩
  have u := conc.2 r l a b k
  have v := conc.2 l r a b k
  simp only [smul_eq_mul] at u v
  rw [show (x - z) / (1 - z) * 1 + (1 - x) / (1 - z) * z = x by field_simp; ring] at u
  rw [show (x - z) / (1 - z) * z + (1 - x) / (1 - z) * 1 = 1 - x + z by field_simp; ring] at v
  have w := inc (show 1 - x + z ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show y ∈ Icc (0 : ℝ) 1 from ⟨by linarith, hy⟩) (by linarith)
  linarith only [u, v, w, congrArg (fun t => t * (G 1 + G z)) k]

/-- The saturated prefix gives a lower bound for all actual capacities.
G n and S n are the actual and saturated prefix functions. -/
theorem capacity {G S f u : ℕ → ℝ → ℝ} (base : G 0 = S 0)
    (inc : ∀ n, MonotoneOn (G n) (Icc 0 1))
    (conc : ∀ n, ConcaveOn ℝ (Icc 0 1) (G n))
    (step : ∀ n v, G (n + 1) v = G n (f n v))
    (sat : ∀ n v, S (n + 1) v = S n (u n v))
    (one : ∀ n, u n 1 = 1)
    (bounds : ∀ n, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f n v ∧ f n v ≤ f n 1 ∧
      f n 1 ≤ 1 ∧ u n v ∈ Icc (0 : ℝ) 1 ∧ 1 - u n v ≤ f n 1 - f n v)
    (n : ℕ) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    S n 1 - S n v ≤ G n 1 - G n v := by
  induction n generalizing v with
  | zero => rw [base]
  | succ n ih =>
    obtain ⟨a, b, c, d, e⟩ := bounds n v hv
    rw [step, step, sat, sat, one]
    exact (ih (u n v) d).trans (shift (inc n) (conc n) a b c d.2 e)

theorem target {G S : ℝ → ℝ} {t m : ℝ} (ht : t ≤ 1)
    (cont : ContinuousOn G (Icc t 1))
    (bound : S 1 - S t ≤ G 1 - G t) (lt : m < G 1)
    (request : G 1 - m ≤ S 1 - S t) : ∃ x ∈ Icc t 1, G x = m :=
  intermediate_value_Icc ht cont (show m ∈ Icc (G t) (G 1) from
    ⟨by linarith, lt.le⟩)

/-- Telescoping of input errors for a finite block, without any
Lipschitz estimate on the individual transfers. -/
theorem room {u : ℕ → ℝ} {e : ℝ} (start : u 0 = 949 / 1000)
    (step : ∀ i, u (i + 1) ≤ u i + e) {L : ℕ} (size : L * e ≤ 1 / 1000) :
    u L ≤ 19 / 20 := by
  have aux (n : ℕ) : u n ≤ 949 / 1000 + n * e := by
    induction n with
    | zero => simp [start]
    | succ n ih => push_cast; linarith [step n]
  linarith [aux L, size]

open Filter Topology

/-- Prescribe the indices before the intermediate masses are known.
An arbitrary positive null sequence is allowed, with no monotonicity. -/
theorem schedule {a b : ℕ → ℝ} {w : ℝ}
    (decay : Tendsto a atTop (𝓝 0)) (above : ∀ i, w < b i) :
    ∃ N : ℕ → ℕ, N 0 = 0 ∧ StrictMono N ∧
      ∀ k ≥ 1, ∀ n ≥ N k, (k : ℝ) * a n ≤ b (k + 1) - w := by
  have thresholds : ∀ k : ℕ, ∃ j, ∀ n ≥ j, (k : ℝ) * a n ≤ b (k + 1) - w := by
    intro k
    have h := (decay.const_mul (k : ℝ)).eventually
      (gt_mem_nhds (show (k : ℝ) * 0 < b (k + 1) - w by linarith [above (k + 1)]))
    exact eventually_atTop.1 (h.mono fun _ hlt => le_of_lt hlt)
  choose j hj using thresholds
  let N : ℕ → ℕ := Nat.rec 0 (fun k s => max (s + 1) (j (k + 1)))
  refine ⟨N, rfl, strictMono_nat_of_lt_succ (fun k =>
    (Nat.lt_succ_self (N k)).trans_le (le_max_left _ _)), ?_⟩
  rintro (_|k) hk n hn
  · omega
  · exact hj (k + 1) n ((le_max_right _ _).trans hn)

/-- The conclusion holds along the entire tail, not just at selected
indices. The hypothesis on m is the output of block interpolation. -/
theorem slow {a b m : ℕ → ℝ} {w : ℝ} {N : ℕ → ℕ}
    (pos : ∀ n, 0 < a n) (inc : StrictMono N)
    (times : ∀ k ≥ 1, ∀ n ≥ N k, (k : ℝ) * a n ≤ b (k + 1) - w)
    (hit : ∀ k, m (N k) = b k) (desc : Antitone m) :
    Tendsto (fun n => (m n - w) / a n) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop (N (K + 1))] with n hn
  obtain ⟨k, hk, h, l⟩ := inc.tendsto_atTop.exists_le_lt_succ hn
  have big : R ≤ (k : ℝ) := hK.le.trans (by exact_mod_cast (show K ≤ k by omega))
  have t := desc l.le
  rw [hit] at t
  exact big.trans ((le_div_iff₀ (pos n)).mpr
    ((times k (by omega) n h).trans (sub_le_sub_right t w)))

end RotationFloorInsert
