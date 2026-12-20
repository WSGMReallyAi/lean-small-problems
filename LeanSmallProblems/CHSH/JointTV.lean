module

public import LeanSmallProblems.CHSH.JointGap

/-! # Two total-variation estimates for finite contexts -/

@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Joint

variable {X Y : Type*} [Fintype X] [Fintype Y]

def tv (P Q : X → Y → ℝ) := (∑ i, ∑ j, |P i j - Q i j|) / 2

def prodLaw (p : X → ℝ) (q : Y → ℝ) (i : X) (j : Y) := p i * q j

def marginal (P : X → Y → ℝ) (i : X) := ∑ j, P i j

/-- X records Alice and the active receiver, Y all spectators together.
Freezing X to the observed marginal costs at most a factor of two. -/
theorem freeze (P : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1) :
    tv P (prodLaw (marginal P) q) ≤ 2 * tv P (prodLaw p q) := by
  have row (i : X) :
      ∑ j, |P i j - prodLaw (marginal P) q i j| ≤ 2 * ∑ j, |P i j - prodLaw p q i j| := by
    have h : |p i - marginal P i| ≤ ∑ j, |P i j - prodLaw p q i j| := by
      have g := abs_sum_le_sum_abs (fun j => P i j - p i * q j) univ
      rw [sum_sub_distrib, ← mul_sum, hs, mul_one, abs_sub_comm] at g
      exact g
    calc
      _ ≤ ∑ j, (|P i j - prodLaw p q i j| + |p i - marginal P i| * q j) := by
        apply sum_le_sum
        intro j _
        have e := abs_sub_le (P i j) (p i * q j) (marginal P i * q j)
        rw [← sub_mul, abs_mul, abs_of_nonneg (hq j)] at e
        exact e
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, hs, mul_one]; linarith
  have a := sum_le_sum (s := univ) (fun i _ => row i)
  rw [← mul_sum] at a
  unfold tv
  linarith

/-- The common uniform value of the two strings of block parities. -/
def matching [DecidableEq X] (i j : X) : ℝ :=
  if i = j then 1 / (Fintype.card X : ℝ) else 0

private lemma diagonal_cost {p q n : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 < n) :
    min (1/n) (p*q) ≤ (p+q) / (2 * √n) := by
  have r := Real.sqrt_pos.mpr hn
  have a := Real.sq_sqrt hn.le
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (2 / √n) (p+q) with h|h
  · apply le_trans _ h
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    field_simp
    nlinarith
  · rw [le_div_iff₀ r] at h
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have b : 4*p*q ≤ (p+q)^2 := by nlinarith [sq_nonneg (p-q)]
    nlinarith only [mul_le_mul_of_nonneg_right b r.le,
      mul_le_mul_of_nonneg_right h (add_nonneg hp hq)]

/-- After local parity postprocessing a compressed receiver law is a product.
No assumption on the two factors other than normalization and positivity. -/
theorem matching_gap [DecidableEq X] [Nonempty X] (p q : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (sp : ∑ i, p i = 1) (sq : ∑ j, q j = 1) :
    1 - 1 / √(Fintype.card X : ℝ) ≤ tv matching (prodLaw p q) := by
  let n := (Fintype.card X : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have row (i : X) :
      1 / n + p i - (p i + q i) / √n ≤ ∑ j, |matching i j - prodLaw p q i j| := by
    have b := diagonal_cost (hp i) (hq i) hn
    rw [mul_comm (2 : ℝ), ← div_div] at b
    have lb : ∑ j, (p i * q j + if i = j then 1 / n - (p i + q i) / √n else 0) ≤
        ∑ j, |matching i j - prodLaw p q i j| := by
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        simp only [matching, prodLaw, ite_true]
        change _ ≤ |1 / n - p i * q i|
        rcases min_le_iff.mp b with e|e
        · linarith [neg_le_abs (1 / n - p i * q i)]
        · linarith [le_abs_self (1 / n - p i * q i)]
      · simp only [matching, h, ite_false, add_zero, prodLaw, zero_sub, abs_neg]
        exact le_abs_self _
    rw [sum_add_distrib, ← mul_sum, sq, mul_one, sum_ite_eq,
      ite_eq_left_iff.mpr (fun h => (h (mem_univ i)).elim)] at lb
    linarith
  have g := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_sub_distrib, sum_add_distrib, sp, sum_const, card_univ, nsmul_eq_mul,
      ← sum_div, sum_add_distrib, sp, sq] at g
  change n * (1/n) + 1 - (1+1)/√n ≤ _ at g
  rw [mul_one_div_cancel hn.ne', add_div] at g
  change 1 - 1/√n ≤ _
  unfold tv
  linarith

end CHSH.Quantum.Joint
