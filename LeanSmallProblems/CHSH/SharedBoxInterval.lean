module
public import LeanSmallProblems.CHSH.Shared

/-! # Exact signed movement in an outcome group

The cost of two signed bins of masses y and v - y is the compulsory
movement |v| / 2 plus the distance of y from the interval between 0 and v.
The minimum extra cost with prescribed group mass is the distance to the
sum interval. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.BoxPrice

def gap (l u y : ℝ) : ℝ := max 0 (max (l - y) (y - u))
def lo (v : ℝ) : ℝ := min v 0
def hi (v : ℝ) : ℝ := max v 0

theorem lo_hi (v : ℝ) : lo v ≤ hi v := (min_le_left _ _).trans (le_max_left _ _)

theorem hi_sum_lo (v : ℝ) : hi v + lo v = v := by
  unfold hi lo
  rcases le_total v 0 with h|h
  · rw [max_eq_right h, min_eq_left h, zero_add]
  rw [max_eq_left h, min_eq_right h, add_zero]

theorem hi_sub_lo (v : ℝ) : hi v - lo v = |v| := by
  unfold hi lo
  rcases le_total v 0 with h|h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h, zero_sub]
  rw [max_eq_left h, min_eq_right h, abs_of_nonneg h, sub_zero]

theorem gap_eq_abs {l u y : ℝ} (h : l ≤ u) :
    2 * gap l u y = |y - l| + |u - y| - (u - l) := by
  unfold gap
  rcases le_total y l with h1|h1
  · rw [max_eq_left (show y - u ≤ l - y by linarith), max_eq_right (by linarith),
      abs_of_nonpos (by linarith : y - l ≤ 0), abs_of_nonneg (by linarith : 0 ≤ u - y)]
    ring
  rcases le_total y u with h2|h2
  · rw [max_eq_left (max_le (by linarith : l - y ≤ 0) (by linarith : y - u ≤ 0)),
      abs_of_nonneg (by linarith : 0 ≤ y - l), abs_of_nonneg (by linarith : 0 ≤ u - y)]
    ring
  rw [max_eq_right (show l - y ≤ y - u by linarith), max_eq_right (by linarith),
    abs_of_nonneg (by linarith : 0 ≤ y - l), abs_of_nonpos (by linarith : u - y ≤ 0)]
  ring

theorem split_move (v y : ℝ) :
    |y| + |v - y| = |v| + 2 * gap (lo v) (hi v) y := by
  rw [gap_eq_abs (lo_hi v), hi_sub_lo]
  unfold hi lo
  rcases le_total v 0 with h|h
  · rw [max_eq_right h, min_eq_left h, zero_sub, abs_neg, abs_sub_comm y v]
    ring
  rw [max_eq_left h, min_eq_right h, sub_zero]
  ring

theorem gap_zero {l u y : ℝ} (h : l ≤ y) (h' : y ≤ u) : gap l u y = 0 :=
  max_eq_left (max_le (sub_nonpos.mpr h) (sub_nonpos.mpr h'))

theorem gap_nonneg (l u y : ℝ) : 0 ≤ gap l u y := le_max_left _ _

theorem gap_left {l u y : ℝ} (h : l ≤ u) (hy : y ≤ l) : gap l u y = l - y := by
  rw [gap, max_eq_left (show y - u ≤ l - y by linarith), max_eq_right (by linarith)]

theorem gap_right {l u y : ℝ} (h : l ≤ u) (hy : u ≤ y) : gap l u y = y - u := by
  rw [gap, max_eq_right (show l - y ≤ y - u by linarith), max_eq_right (by linarith)]

theorem gap_split {l u m v y : ℝ} (h : l ≤ u) (h' : m ≤ v) :
    ∃ a b, a + b = y ∧ gap l u a + gap m v b = gap (l + m) (u + v) y := by
  by_cases hy : y ≤ l + m
  · refine ⟨l, y - l, by ring, ?_⟩
    rw [gap_zero le_rfl h, gap_left h' (by linarith), gap_left (add_le_add h h') hy]
    ring
  by_cases hz : u + v ≤ y
  · refine ⟨u, y - u, by ring, ?_⟩
    rw [gap_zero h le_rfl, gap_right h' (by linarith), gap_right (add_le_add h h') hz]
    ring
  refine ⟨min u (y - m), y - min u (y - m), by ring, ?_⟩
  have h1 : l ≤ min u (y - m) := le_min h (by linarith)
  have h2 : m ≤ y - min u (y - m) := by linarith [min_le_right u (y - m)]
  have h3 : y - min u (y - m) ≤ v := by
    have : y - v ≤ min u (y - m) := le_min (by linarith) (by linarith)
    linarith
  rw [gap_zero h1 (min_le_left _ _), gap_zero h2 h3,
    gap_zero (not_le.mp hy).le (not_le.mp hz).le, add_zero]

variable {I : Type*} (S : Finset I) (v : I → ℝ)

def low := ∑ i ∈ S, lo (v i)
def high := ∑ i ∈ S, hi (v i)
def over (y : I → ℝ) := ∑ i ∈ S, gap (lo (v i)) (hi (v i)) (y i)

theorem low_high : low S v ≤ high S v := sum_le_sum (fun _ _ => lo_hi _)

theorem group_gap (y : I → ℝ) :
    gap (low S v) (high S v) (∑ i ∈ S, y i) ≤ over S v y := by
  have hl (i : I) : lo (v i) - y i ≤ gap (lo (v i)) (hi (v i)) (y i) :=
    le_max_of_le_right (le_max_left _ _)
  have hu (i : I) : y i - hi (v i) ≤ gap (lo (v i)) (hi (v i)) (y i) :=
    le_max_of_le_right (le_max_right _ _)
  unfold over gap low high
  refine max_le (sum_nonneg fun _ _ => le_max_left _ _) (max_le ?_ ?_)
  · rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ => hl i
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => hu i

theorem realize_group (hs : S.Nonempty) (Y : ℝ) :
    ∃ y : I → ℝ, ∑ i ∈ S, y i = Y ∧ over S v y = gap (low S v) (high S v) Y := by
  classical
  induction S using Finset.induction_on generalizing Y with
  | empty => simp at hs
  | @insert i S hi' ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨a,b,hab,hg⟩ := gap_split (y := Y) (lo_hi (v i)) (low_high S v)
      obtain ⟨f,hf,hf'⟩ := ih hn b
      refine ⟨Function.update f i a, ?_, ?_⟩
      · rw [sum_insert hi', Function.update_self]
        rw [sum_congr (s₂ := S) rfl (g := f) fun j hj =>
          Function.update_of_ne (ne_of_mem_of_not_mem hj hi') _ _, hf, hab]
      unfold over low high
      rw [sum_insert hi', sum_insert hi', sum_insert hi', Function.update_self]
      have he : over S v (Function.update f i a) = over S v f := by
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi')]
      change gap _ _ a + over S v (Function.update f i a) = _
      rw [he, hf']
      exact hg
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨fun _ => Y, by simp, by simp [over, low, high]⟩

end CHSH.Quantum.Shared.BoxPrice
