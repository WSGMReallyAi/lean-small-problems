module

public import LeanSmallProblems.GillSmallGap
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

/-! The two-state witness gives a quadratic score loss on sorted rivals. -/
@[expose] public section
noncomputable section
namespace Gill.SmallGap
open List
variable {A : Type} {a b : A} {r : ℝ} {n i j B : ℕ}

private theorem sorted (ab : a ≠ b) (hr : 0 ≤ r) (hu : r ≤ 1) (n i j : ℕ) :
    (witness a b n hr hu).score (replicate i a ++ replicate j b) =
      r ^ n / 2 + r ^ (2 * j) * (r ^ i - r ^ n / 2) := by
  unfold witness
  rw [score_eq]
  let f := update a b r (r ^ n)
  have first (l : ℕ) : (replicate l a).foldl f 1 = r ^ l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [replicate_succ', foldl_append, ih, foldl_cons, foldl_nil]
      simp [f, update, pow_succ']
  rw [foldl_append, first]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [replicate_succ', foldl_append, ih, foldl_cons, foldl_nil,
      show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
    simp only [update, ite_eq_right ab.symm, ite_true]
    ring

/-- The loss identity uses only the fixed length of the rival. -/
theorem loss_identity (ab : a ≠ b) (hr : 0 ≤ r) (hu : r ≤ 1) (len : i + j = n + n) :
    let M := witness a b n hr hu
    2 * r ^ n * (M.score (replicate n a ++ replicate n b) -
      M.score (replicate i a ++ replicate j b)) = r ^ (2 * j) * (r ^ i - r ^ n) ^ 2 := by
  dsimp only
  rw [sorted ab hr hu, sorted ab hr hu]
  have eq : r ^ (2 * j) * (r ^ i) ^ 2 = r ^ (2 * n) * (r ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show 2 * j + i * 2 = 2 * n + n * 2 by omega]
  linarith

private theorem step_loss (hr : 0 ≤ r) (hu : r ≤ 1) (low : 1 / 2 ≤ r ^ n)
    (le : i ≤ j) (cap : j ≤ n + n) :
    ((j : ℝ) - i) * (1 - r) / 4 ≤ r ^ i - r ^ j := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have h : 1 / 4 ≤ r ^ j := by
      apply le_trans _ (pow_le_pow_of_le_one hr hu (show j ≤ n + n by omega))
      rw [pow_add]
      nlinarith
    rw [pow_succ, Nat.cast_succ]
    linarith [ih (by omega), mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu)]

private theorem square_loss (hr : 0 ≤ r) (hu : r ≤ 1) (low : 1 / 2 ≤ r ^ n)
    (cap : i ≤ n + n) (far : n + B < i ∨ i + B < n) :
    ((B : ℝ) * (1 - r) / 4) ^ 2 ≤ (r ^ i - r ^ n) ^ 2 := by
  have p : 0 ≤ (B : ℝ) * (1 - r) / 4 := by have := sub_nonneg.mpr hu; positivity
  rcases far with left | right
  · rw [show (r ^ i - r ^ n) ^ 2 = (r ^ n - r ^ i) ^ 2 by ring]
    apply pow_le_pow_left₀ p _ 2
    have le : (B : ℝ) ≤ (i : ℝ) - n := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show B + n ≤ i by omega)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr hu))
      (by norm_num)).trans (step_loss hr hu low (show n ≤ i by omega) cap)
  · apply pow_le_pow_left₀ p _ 2
    have le : (B : ℝ) ≤ (n : ℝ) - i := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show B + i ≤ n by omega)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr hu))
      (by norm_num)).trans (step_loss hr hu low (show i ≤ n by omega) (by omega))

/-- A two-state component controls every sorted rival outside radius B. -/
theorem deviation (ab : a ≠ b) (hn : 0 < n) :
    ∃ M : PFA A 2,
      (∀ v : List A, v.length = n + n → v ≠ replicate n a ++ replicate n b →
        M.score v ≤ M.score (replicate n a ++ replicate n b)) ∧
      ∀ (i j B : ℕ), i + j = n + n → (n + B < i ∨ i + B < n) →
        (B : ℝ) ^ 2 ≤ 2048 * (n : ℝ) ^ 2 * (M.score (replicate n a ++ replicate n b) -
          M.score (replicate i a ++ replicate j b)) := by
  let r : ℝ := 1 - 1 / (2 * n)
  obtain ⟨hr,hu,_⟩ := estimate hn
  change 0 ≤ r at hr
  change r ≤ 1 at hu
  have low : 1 / 2 ≤ r ^ n := by
    apply le_trans _ (one_add_mul_sub_le_pow (show -1 ≤ r by linarith) n)
    unfold r
    field_simp
    linarith
  let M := witness a b n hr hu
  refine ⟨M, ?_, ?_⟩
  · intro v len ne
    exact (le_add_of_nonneg_right (by positivity)).trans (margin ab hr hu n n v len ne)
  intro i j B len far
  let Δ := M.score (replicate n a ++ replicate n b) - M.score (replicate i a ++ replicate j b)
  have id : 2 * r ^ n * Δ = r ^ (2 * j) * (r ^ i - r ^ n) ^ 2 :=
    loss_identity ab hr hu len
  have pos : 0 ≤ Δ := nonneg_of_mul_nonneg_right (id.symm ▸
    (show 0 ≤ r ^ (2 * j) * (r ^ i - r ^ n) ^ 2 by positivity)) (by linarith)
  have surv : 1 / 16 ≤ r ^ (2 * j) := by
    apply le_trans _ (pow_le_pow_of_le_one hr hu (show 2 * j ≤ n * 4 by omega))
    rw [pow_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) low 4
    norm_num at h
    exact h
  have bound : ((B : ℝ) * (1 - r) / 4) ^ 2 ≤ 32 * Δ := by
    have a1 := square_loss hr hu low (show i ≤ n + n by omega) far
    linarith [mul_le_mul_of_nonneg_right surv (sq_nonneg (r ^ i - r ^ n)),
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hr hu) pos]
  rw [show 1 - r = 1 / (2 * n) by unfold r; ring] at bound
  change _ ≤ 2048 * (n : ℝ) ^ 2 * Δ
  field_simp at bound
  linarith

end Gill.SmallGap
