module
public import LeanSmallProblems.BlackHoles.RotationPoolRow

/-! # Pairwise completion of squares before summing over field labels -/
@[expose] public section
noncomputable section
namespace RotationPoolGram
open RotationJointVector RotationVectorBridge RotationPoolRow

variable {ι : Type*} [DecidableEq ι] {G : ι → ι → ℝ} {b : ℝ} {τ σ : ι → ℝ}

def cross (G : ι → ι → ℝ) (τ x p q : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else 2 * τ i * frac (G i i) (x i) *
    ((1 + G i j) * p j ^ 2 + (1 - G i j) * q j ^ 2)

def entry (G : ι → ι → ℝ) (τ x p q : ι → ℝ) (b w : ℝ) (i j : ι) : ℝ :=
  4 * ((2 * G i j - 2) * x i ^ 2 * p j ^ 2 - 4 * (x i * p i) * (x j * p j) +
    (2 + b - 2 * G i j) * x i ^ 2 * q j ^ 2 + (4 + b) * (x i * q i) * (x j * q j)) +
  w * cross G τ x p q i j +
  (if i = j then 8 * (3 - G i i) * x i ^ 2 * p i ^ 2 else 0)

theorem off (h : Test G b τ σ) (x p q : ι → ℝ) {w : ℝ} {i j : ι} (hne : i ≠ j)
    (hw : 1 + 4 * x i ^ 2 ≤ w) :
    16 * ((x i * p j) ^ 2 - x i * p i * (x j * p j)) +
      4 * (4 + b) * ((x i * q j) ^ 2 + x i * q i * (x j * q j)) ≤
        entry G τ x p q b w i j := by
  have k := changeWeight (h.diag i) (h.nonneg i) (h.weight i) (h.scale i) hw
  have l := h.left i j hne
  have r := h.right i j hne
  have lp : 0 ≤ 1 + G i j := by
    by_contra! hn
    linarith only [l, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 1 + σ i by linarith [h.nonneg i]) hn.le]
  have rp : 0 ≤ 1 - G i j := by
    by_contra! hn
    linarith only [r, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 1 + σ i by linarith [h.nonneg i]) hn.le]
  simp only [entry, cross, hne, ite_false]
  linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (x i * p j)),
    mul_le_mul_of_nonneg_right r (sq_nonneg (x i * q j)),
    mul_le_mul_of_nonneg_right k (mul_nonneg lp (sq_nonneg (p j))),
    mul_le_mul_of_nonneg_right k (mul_nonneg rp (sq_nonneg (q j)))]

theorem pair (h : Test G b τ σ) (x p q : ι → ℝ) {w : ℝ}
    (hw : ∀ i, 1 + 4 * x i ^ 2 ≤ w) (i j : ι) :
    0 ≤ entry G τ x p q b w i j + entry G τ x p q b w j i := by
  by_cases e : i = j
  · subst j
    simp only [entry, cross, ite_true]
    linarith only [mul_le_mul_of_nonneg_right (h.cap i) (sq_nonneg (x i * q i))]
  linarith only [off h x p q e (hw i), off h x p q (Ne.symm e) (hw j),
    sq_nonneg (x i * p j - x j * p i),
    mul_nonneg (show 0 ≤ 4 + b by linarith [h.pos]) (sq_nonneg (x i * q j + x j * q i))]

variable [Fintype ι]

theorem identity (G : ι → ι → ℝ) (τ x p q X : ι → ℝ) (u T b w : ℝ) :
    let j := jet G x p q X u T
    (∑ i, ∑ k, entry G τ x p q b w i k) =
      4 * (P 4 (sqn p) j + Q 4 (1 + b / 4) (sqn q) j - (4 - b) * sqn x * sqn q) +
      w * (∑ i, ∑ k, cross G τ x p q i k) +
      ∑ i, 8 * (3 - G i i) * x i ^ 2 * p i ^ 2 := by
  intro j
  simp only [P, Q, j, jet]
  rw [mul_assoc (2 - 4 : ℝ) (sqn x), mul_assoc (2 + 4 : ℝ) (sqn x), mul_assoc (4 - b) (sqn x)]
  simp only [sqn, entry, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · simp

theorem gram (h : Test G b τ σ) (x p q X : ι → ℝ) (u T : ℝ) {w : ℝ}
    (hw : ∀ i, 1 + 4 * x i ^ 2 ≤ w) :
    let j := jet G x p q X u T
    0 ≤ 4 * (P 4 (sqn p) j + Q 4 (1 + b / 4) (sqn q) j - (4 - b) * sqn x * sqn q) +
      w * (∑ i, ∑ k, cross G τ x p q i k) +
      ∑ i, 8 * (3 - G i i) * x i ^ 2 * p i ^ 2 := by
  change 0 ≤ _
  rw [← identity]
  have e := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun k _ => pair h x p q hw i k
  simp only [Finset.sum_add_distrib] at e
  rw [Finset.sum_comm] at e
  rw [Finset.sum_comm]
  linarith

end RotationPoolGram
