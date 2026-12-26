module
public import LeanSmallProblems.BlackHoles.RotationFloorReset
public import LeanSmallProblems.BlackHoles.RotationFloorRegular

/-! # Packing of arbitrary groups of genuine missing endpoints
The input distinguishes a constraint-minimizing area from a
zero-parameter orbit that was only obtained by truncation.
-/
@[expose] public section
noncomputable section
namespace RotationFloorPacking
open Real Set Finset RotationFloorReset

structure Cut (H J e g : ℝ) where
  A : ℝ
  T : ℝ
  u : ℝ
  v : ℝ
  pos : 0 < A
  range : 2 * J ≤ u ∧ u ≤ 2 * H
  metric : 4 * H * v = (2 * H - u) ^ 2
  trial : g ≤ v / A
  depth : ∀ s : ℝ, 0 ≤ s → s * (T - 2) ≤ log A + s ^ 2 * (-log H)
  early : T < e → (2 * H - u) * exp (e - T) ≤ 4 * (H - J)

theorem single {H J e g s : ℝ} (c : Cut H J e g)
    (ph : 0 < H) (pj : 0 < J) (lt : J < H) (pg : 0 ≤ g)
    (ps : 0 ≤ s) (us : s < 1) :
    exp (s * e / 2) * √g ≤ 2 * exp s / ((1 - s ^ 2) / 2) *
      (H ^ ((1 - s ^ 2) / 2) - J ^ ((1 - s ^ 2) / 2)) := by
  let b := (1 - s ^ 2) / 2
  have pb : 0 < b := by unfold b; nlinarith
  have ub : b ≤ 1 := by unfold b; nlinarith
  let d := 1 - J / H
  have pd : 0 < d := sub_pos.mpr ((div_lt_one ph).mpr lt)
  have ud : d < 1 := sub_lt_self _ (div_pos pj ph)
  have step : H * (1 - d) = J := by unfold d; field_simp; ring
  have h := RotationFloorRegular.budget ph pd ud pb
  rw [min_eq_left ub, step] at h
  have bd := pair ph lt.le pg c.pos ps (by linarith) c.range.1 c.range.2
    (price ph c.pos c.metric c.trial) (c.depth s ps) c.early
  have eq : H ^ b * H ^ ((1 + s ^ 2) / 2) = H := by
    rw [← rpow_add ph, show b + (1 + s ^ 2) / 2 = 1 by unfold b; ring, rpow_one]
  have m := mul_le_mul_of_nonneg_left bd (rpow_nonneg ph.le b)
  rw [← mul_assoc, eq] at m
  have md : exp (s * e / 2) * √g ≤ 2 * exp s * (H ^ b * d) := by
    apply le_of_mul_le_mul_left _ ph
    nlinarith only [m, congrArg (fun x => x * (2 * exp s * H ^ b)) step]
  refine md.trans ?_
  change _ ≤ 2 * exp s / b * (H ^ b - J ^ b)
  rw [div_mul_eq_mul_div, le_div_iff₀ pb]
  nlinarith only [mul_le_mul_of_nonneg_left h (exp_pos s).le]

/-- Choose any increasing sequence of cuts, not necessarily consecutive. -/
theorem groups {H e m : ℕ → ℝ}
    (pos : ∀ i, 0 < H i) (decr : StrictAnti H) (mass : Antitone m)
    (cuts : ∀ i j, i < j → Nonempty (Cut (H i) (H j) (e i) (m i - m j)))
    {f : ℕ → ℕ} (ordered : StrictMono f) {s : ℝ} (ps : 0 ≤ s) (us : s < 1) :
    Summable (fun i => exp (s * e (f i) / 2) * √(m (f i) - m (f (i + 1)))) := by
  let b := (1 - s ^ 2) / 2
  let K := 2 * exp s / b
  have pb : 0 < b := by unfold b; nlinarith
  have pk : 0 ≤ K := by unfold K; positivity
  apply summable_of_sum_range_le (c := K * H (f 0) ^ b) (by intro; positivity)
  intro n
  calc
    _ ≤ ∑ i ∈ range n, K * (H (f i) ^ b - H (f (i + 1)) ^ b) := by
      refine sum_le_sum (fun i _ => ?_)
      have lt := ordered (Nat.lt_succ_self i)
      exact single (cuts _ _ lt).some (pos _) (pos _) (decr lt)
        (sub_nonneg.mpr (mass lt.le)) ps us
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_range_sub' (fun i => H (f i) ^ b)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (rpow_nonneg (pos _).le _)) pk

/-- A block has one distance weight, with a sharper area-difference
budget than treating its gaps independently. -/
theorem block {H e m : ℕ → ℝ}
    (pos : ∀ i, 0 < H i) (decr : StrictAnti H) (mass : Antitone m)
    (ordered : Monotone e)
    (cuts : ∀ i, Nonempty (Cut (H i) (H (i + 1)) (e i) (m i - m (i + 1))))
    (l n : ℕ) :
    H (l + n) * exp (e l / 2) * (∑ i ∈ range n, √(m (l + i) - m (l + i + 1))) ≤
      2 * exp 1 * (H l - H (l + n)) := by
  have h (i : ℕ) := (cuts i).some
  have b (i : ℕ) := pair (pos i) (decr (Nat.lt_succ_self i)).le
    (sub_nonneg.mpr (mass (Nat.le_succ i))) (h i).pos zero_le_one
      (by norm_num : (1 : ℝ) ≤ 2) (h i).range.1 (h i).range.2
      (price (pos i) (h i).pos (h i).metric (h i).trial)
      ((h i).depth 1 zero_le_one) (h i).early
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, 2 * exp 1 * (H (l + i) - H (l + (i + 1))) := by
      refine sum_le_sum fun i hi => ?_
      rw [← Nat.add_assoc]
      have k := b (l + i)
      norm_num at k
      rw [← mul_assoc] at k
      apply le_trans _ k
      have hn := mem_range.mp hi
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (decr.antitone (by omega))
          (exp_le_exp.mpr (by gcongr; exact ordered (by omega))) (exp_pos _).le
          (pos _).le) (sqrt_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, sum_range_sub' (fun i => H (l + i)), Nat.add_zero]

end RotationFloorPacking
