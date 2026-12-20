module

public import LeanSmallProblems.CHSH.SharedDual

/-! # Sharp count tests for independent games against classical shared seeds -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Game

/-- Expected payoff as a function of the number of wins. -/
def pay : List ℝ → (ℕ → ℝ) → ℝ
  | [], g => g 0
  | x :: xs, g => (1-x) * pay xs g + x * pay xs (fun k => g (k+1))

def iid (p : ℝ) (n : ℕ) (g : ℕ → ℝ) := pay (List.replicate n p) g

lemma ordered {xs : List ℝ} (h : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1)
    {f g : ℕ → ℝ} (le : ∀ k, f k ≤ g k) : pay xs f ≤ pay xs g := by
  induction xs generalizing f g with
  | nil => exact le 0
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    rw [pay, pay]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hs le) (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_left (ih hs fun k => le (k+1)) hx.1)

lemma domination {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {xs : List ℝ} (h : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) q)
    {g : ℕ → ℝ} (mono : Monotone g) : pay xs g ≤ iid q xs.length g := by
  induction xs generalizing g with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    have l : iid q xs.length g ≤ iid q xs.length (fun k => g (k+1)) := by
      apply ordered _ (fun k => mono (Nat.le_succ k))
      intro j hj
      rw [(List.mem_replicate.mp hj).2]
      exact hq
    have e := ih hs (g := fun k => g (k+1)) (fun _ _ le => mono (Nat.succ_le_succ le))
    rw [List.length_cons, iid, List.replicate_succ, pay, pay]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih hs mono)
      (sub_nonneg.mpr (hx.2.trans hq.2))) (mul_le_mul_of_nonneg_left e hx.1)).trans
    unfold iid at *
    linarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr l)]

/-- The test that accepts whenever the target likelihood is at least the reference. -/
def test (p q : ℝ) (n k : ℕ) : ℝ :=
  if q ^ k * (1-q) ^ (n-k) ≤ p ^ k * (1-p) ^ (n-k) then 1 else 0

lemma test_mono {p q : ℝ} (hq : 0 < q) (hpq : q ≤ p) (hp : p < 1) (n : ℕ) :
    Monotone (test p q n) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold test
  split
  next h =>
    have he : q ^ (k+1) * (1-q) ^ (n-(k+1)) ≤ p ^ (k+1) * (1-p) ^ (n-(k+1)) := by
      rw [pow_succ, pow_succ]
      by_cases hk : k < n
      · rw [show n-k = n-(k+1)+1 by omega, pow_succ, pow_succ] at h
        have u : 0 ≤ 1-p := sub_nonneg.mpr hp.le
        have v : 0 < 1-q := by linarith
        have pp : 0 ≤ p := hq.le.trans hpq
        apply le_of_mul_le_mul_right _ v
        have b := mul_le_mul_of_nonneg_right h hq.le
        have w : q*(1-p) ≤ p*(1-q) := by linarith
        nlinarith only [b, mul_le_mul_of_nonneg_left w
          (show 0 ≤ p^k * (1-p)^(n-(k+1)) by positivity)]
      · simp only [show n-(k+1) = 0 by omega, pow_zero, mul_one]
        rw [← pow_succ, ← pow_succ]
        exact pow_le_pow_left₀ hq.le hpq _
    simp [he]
  · split <;> norm_num

private lemma best_aux (p q a b : ℝ) (n : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ k, k ≤ n → g k =
      if b * q ^ k * (1 - q) ^ (n - k) ≤ a * p ^ k * (1 - p) ^ (n - k) then 1 else 0) :
    a * iid p n f - b * iid q n f ≤ a * iid p n g - b * iid q n g := by
  induction n generalizing a b f g with
  | zero =>
    have e := hg 0 le_rfl
    simp only [iid, List.replicate_zero, pay, e, Nat.sub_self, pow_zero, mul_one]
    split <;> nlinarith [(hf 0).1, (hf 0).2]
  | succ n ih =>
    have no := ih (a*(1-p)) (b*(1-q)) f g hf (by
      intro k hk
      rw [hg k (by omega), show n+1-k = n-k+1 by omega, pow_succ, pow_succ]
      ring_nf)
    have yes := ih (a*p) (b*q) (fun k => f (k+1)) (fun k => g (k+1))
      (fun k => hf (k+1)) (by
        intro k hk
        rw [hg _ (by omega), Nat.add_sub_add_right, pow_succ, pow_succ]
        ring_nf)
    unfold iid at *
    simp only [List.replicate_succ, pay]
    linarith

theorem best (p q : ℝ) (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1) :
    iid p n f - iid q n f ≤ iid p n (test p q n) - iid q n (test p q n) := by
  simpa using best_aux p q 1 1 n f (test p q n) hf (by intros; simp [test])

/-- A common monotone test separates the target from *every* mixture
of independent games with individual win probabilities at most q. -/
theorem seed_bound {Ω : Type*} [Fintype Ω] {p q : ℝ}
    (hq : 0 < q) (hpq : q ≤ p) (hp : p < 1) (n : ℕ)
    (w : Ω → ℝ) (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (games : Ω → List ℝ) (len : ∀ j, (games j).length = n)
    (bound : ∀ j, ∀ x ∈ games j, x ∈ Set.Icc (0 : ℝ) q)
    (f : ℕ → ℝ) (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1) :
    iid p n f - iid q n f ≤ iid p n (test p q n) -
      ∑ j, w j * pay (games j) (test p q n) := by
  apply (best p q n f hf).trans
  apply sub_le_sub_left
  have h (j : Ω) : pay (games j) (test p q n) ≤ iid q n (test p q n) := by
    have b := domination (show q ∈ Set.Icc (0 : ℝ) 1 from ⟨hq.le, hpq.trans hp.le⟩)
      (bound j) (test_mono hq hpq hp n)
    rwa [len] at b
  apply (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j)).trans
  rw [← sum_mul, hw', one_mul]

end CHSH.Quantum.Shared.Game
