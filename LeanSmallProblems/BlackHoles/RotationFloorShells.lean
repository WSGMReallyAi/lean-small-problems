module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Two indices suffice for summation at the critical exponent
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorShells
open Set Real Finset

theorem clipped {J H U : ℝ} (pj : 0 ≤ J) (inc : J ≤ H) (ph : 0 < H)
    (pu : 0 < U) (ub : H ≤ 2 * U) :
    (H - J) / (√H * √U) ≤
      2 * (min 2 (√H / √U) - min 2 (√J / √U)) := by
  have hu := sqrt_pos.mpr pu
  have hh := sqrt_pos.mpr ph
  have h : √H / √U ≤ 2 := by
    rw [div_le_iff₀ hu]
    nlinarith [sq_sqrt ph.le, sq_sqrt pu.le]
  have j := (div_le_div_of_nonneg_right (sqrt_le_sqrt inc) hu.le).trans h
  rw [min_eq_right h, min_eq_right j]
  field_simp
  nlinarith [sq_sqrt ph.le, sq_sqrt pj, sq_nonneg (√H - √J)]

theorem geometric {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => exp (-(n : ℝ) * a)) := by
  have h := summable_geometric_of_lt_one (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  simpa only [← exp_natCast_mul, neg_mul, mul_neg] using h

theorem shellBudget {x : ℕ → ℝ} {F : ℕ × ℕ → ℕ → ℝ} {g : ℕ → ℕ × ℕ}
    {a b K : ℝ} (pa : 0 < a) (pb : 0 < b) (pk : 0 ≤ K)
    (px : ∀ i, 0 ≤ x i) (pf : ∀ j i, 0 ≤ F j i)
    (top : ∀ j, F j 0 ≤ 2) (dec : ∀ j, Antitone (F j))
    (cost : ∀ i, x i ≤ K * exp (-((g i).1 : ℝ) * a) * exp (-((g i).2 : ℝ) * b) *
      (F (g i) i - F (g i) (i + 1))) :
    Summable x := by
  let w := fun j : ℕ × ℕ => K * exp (-(j.1 : ℝ) * a) * exp (-(j.2 : ℝ) * b)
  have pos : ∀ j, 0 ≤ w j := fun j => by unfold w; positivity
  have sw : Summable w := ((geometric pa).mul_left K).mul_of_nonneg (geometric pb)
    (fun _ => mul_nonneg pk (exp_pos _).le) (fun _ => (exp_pos _).le)
  apply summable_of_sum_range_le px (c := ∑' j, w j * 2)
  intro n
  let s := (range n).image g
  have image : ∀ i ∈ range n, g i ∈ s := fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to image x]
  refine le_trans ?_ ((sw.mul_right 2).sum_le_tsum s (fun j _ => mul_nonneg (pos j) (by norm_num)))
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ i ∈ range n with g i = j, w j * (F j i - F j (i + 1)) := by
      refine sum_le_sum fun i hi => ?_
      rw [← (mem_filter.mp hi).2]
      exact cost i
    _ ≤ ∑ i ∈ range n, w j * (F j i - F j (i + 1)) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        mul_nonneg (pos j) (sub_nonneg.mpr (dec j (Nat.le_succ i)))
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_range_sub' (F j)]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (pf j n)).trans (top j)) (pos j)

/-- Apply this to the subsequence of marked endpoints, with a separate
area scale for each pair (occupied distance shell, cut offset). -/
theorem critical {e gap H : ℕ → ℝ} {U : ℕ × ℕ → ℝ} {g : ℕ → ℕ × ℕ}
    {a b K : ℝ} (pa : 0 < a) (pb : 0 < b) (pk : 0 ≤ K)
    (ph : ∀ i, 0 < H i) (pu : ∀ j, 0 < U j) (dec : Antitone H)
    (ub : ∀ i, H i ≤ 2 * U (g i))
    (cost : ∀ i, exp (e i / 2) * √(gap i) ≤
      K * exp (-((g i).1 : ℝ) * a) * exp (-((g i).2 : ℝ) * b) *
      ((H i - H (i + 1)) / (√(H i) * √(U (g i))))) :
    Summable (fun i => exp (e i / 2) * √(gap i)) := by
  let F := fun j i => min 2 (√(H i) / √(U j))
  refine shellBudget (F := F) (g := g) pa pb (show 0 ≤ 2 * K by positivity)
    (fun i => by positivity) (fun j i => le_min (by norm_num) (by positivity))
    (fun j => min_le_left ..) (fun j i l h => min_le_min le_rfl
      (div_le_div_of_nonneg_right (sqrt_le_sqrt (dec h)) (sqrt_nonneg _))) ?_
  intro i
  refine (cost i).trans ?_
  have h := clipped (ph (i + 1)).le (dec (Nat.le_succ i)) (ph i) (pu _) (ub i)
  unfold F
  rw [mul_assoc 2 K, mul_assoc 2, mul_assoc 2]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end RotationFloorShells
