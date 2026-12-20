module

public import LeanSmallProblems.FairAffineHull
public import LeanSmallProblems.FairAffineWindow
import Mathlib.Tactic.Linarith

/-! The original unit population weight and freely varying budgets. -/
@[expose] public section
namespace FairMany.Affine
variable {s k m : ℕ} {a c : ℝ}

theorem unit_weight (hs : 1 ≤ s) :
    envelope s 0 (c - 1) ↔ c < 1 + (turn s : ℝ) / corner s := by
  have hp : (0 : ℝ) < corner s := by exact_mod_cast (by unfold corner; omega : 0 < corner s)
  have hr := congrArg (Nat.cast : ℕ → ℝ) (turn_id s).1
  push_cast at hr
  rw [← sub_lt_iff_lt_add' ,lt_div_iff₀ hp]
  constructor
  · intro h; simpa using h.2.1
  intro h
  have z : (c - 1) * (2 * (s : ℝ) + 1) < 2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith [mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 2 * s + 1)]
  refine ⟨?_,by simpa using h,z.le⟩
  by_cases q : 0 ≤ c - 1
  · nlinarith [Nat.cast_nonneg (α := ℝ) s]
  linarith

theorem strict_supply (hs : 1 ≤ s) (hk : 0 < k)
    (b : (m : ℝ) < s + 2 + (1 + (turn s : ℝ) / corner s) * k) :
    Universal (s + 2) m k := by
  let c := ((m : ℝ) - (s + 2 : ℝ)) / k
  have e : (0 : ℝ) < k := by exact_mod_cast hk
  have z : c < 1 + (turn s : ℝ) / corner s := by
    unfold c
    rw [div_lt_iff₀ e]
    linarith
  apply envelope_fair (a := 1) (c := c) hs (by simpa using (unit_weight hs).mpr z) hk
  unfold c
  rw [div_mul_cancel₀ _ e.ne']
  linarith

theorem three_all (hk : 0 < k) (cap : 17 * m < 51 + 28 * k) : Universal 3 m k := by
  apply strict_supply (s := 1) le_rfl hk
  have b : 17 * (m : ℝ) < 51 + 28 * (k : ℝ) := by exact_mod_cast cap
  norm_num [turn,corner]
  linarith

/-- A genuine inner region over all populations and budgets. -/
theorem base (ha : a ≤ 1) (hc : c ≤ 1) : fair a c := by
  intro n m k hn hk h
  have z : (m : ℝ) ≤ n + (k : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) k]
  have : m ≤ n + k := by exact_mod_cast z
  exact small_surplus hn hk (by omega)

theorem interpolate (lo : 0 ≤ c) (hi : c ≤ 1)
    (bound : a < (1 - c) * density 1 + c) : fair a c := by
  rw [fair_iff]
  intro n k hn hk
  have np : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := (le_div_iff₀ np).mp (density_le (k := k) hn)
  have mono := mul_le_mul_of_nonneg_right (density_mono (k := 1) hk) np.le
  have e := (universal_iff_lt hn).mp (small_surplus (by omega) hk le_rfl)
  have z : (n : ℝ) + k + 1 < firstBad n k := by exact_mod_cast e
  linarith [mul_lt_mul_of_pos_right bound np, mul_le_mul_of_nonneg_left
    (mono.trans h) (sub_nonneg.mpr hi), mul_le_mul_of_nonneg_left z.le lo]

end FairMany.Affine
