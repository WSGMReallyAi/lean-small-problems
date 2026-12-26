module
public import LeanSmallProblems.CHSH.DetectorMask
public import Mathlib.Algebra.Module.BigOperators

/-! # Recovering all click patterns from the first-order terms -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*} [DecidableEq I]

/-- The unnormalized amount to subtract at one site. -/
def loss (q : I → ℝ) (i : I) : (I → Bool) → ℝ := q i • gate i 0

/-- The full signed expansion, kept in factored form. -/
def shifted (s : Finset I) (b q : I → ℝ) : (I → Bool) → ℝ :=
  ∏ i ∈ s, (gate i (b i) - loss q i)

/-- The order-zero and order-one part of the same tensor. -/
def leading (s : Finset I) (b q : I → ℝ) : (I → Bool) → ℝ :=
  law s b - ∑ i ∈ s, loss q i * law (s.erase i) b

variable {p b q : I → ℝ} {s : Finset I} {i : I}

theorem leading_insert (hi : i ∉ s) (b q : I → ℝ) :
    leading (insert i s) b q =
      gate i (b i) * leading s b q - loss q i * law s b := by
  rw [leading, leading, law_insert hi, sum_insert hi, erase_insert hi, mul_sub, mul_sum]
  have h (j) (hj : j ∈ s) :
      loss q j * law ((insert i s).erase j) b =
        gate i (b i) * (loss q j * law (s.erase j) b) := by
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
        law_insert (fun h => hi (mem_of_mem_erase h))]
    ring
  rw [sum_congr rfl h]
  ring

/-- No higher-order feasibility hypotheses are needed. We simultaneously propagate
three positive mixtures on the Boolean cube. -/
theorem remainder_mix
    (hp : ∀ j ∈ s, 0 ≤ p j)
    (hb : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 ∧ b j ≤ p j)
    (hq : ∀ j ∈ s, 0 ≤ q j)
    (hk : ∀ t ⊆ s, Mix p t (leading t b q)) :
    Mix p s (shifted s b q - leading s b q) ∧
    Mix p s (law s b - shifted s b q) ∧ Mix p s (shifted s b q) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : shifted (∅ : Finset I) b q = leading ∅ b q := by simp [shifted, leading, law]
    refine ⟨by rw [e, sub_self]; exact .zero, ?_, e.symm ▸ hk ∅ (Subset.refl _)⟩
    have hh : law ∅ b = shifted ∅ b q := by simp [law, shifted]
    rw [hh, sub_self]; exact .zero
  | @insert j t hj ih =>
    have ht : t ⊆ insert j t := subset_insert j t
    obtain ⟨hr, hd, hx⟩ := ih (fun k h => hp k (ht h)) (fun k h => hb k (ht h))
      (fun k h => hq k (ht h)) (fun u h => hk u (h.trans ht))
    obtain ⟨h1, h2, h3⟩ := hb j (mem_insert_self ..)
    have push {x} (h : Mix p t x) : Mix p (insert j t) (gate j (b j) * x) :=
      h.extend hj h1 h2 h3
    have skip {x} (h : Mix p t x) : Mix p (insert j t) (loss q j * x) := by
      rw [loss, smul_mul_assoc]
      exact .scale _ (hq j (mem_insert_self ..))
        (h.extend hj le_rfl zero_le_one (hp j (mem_insert_self ..)))
    have e : shifted (insert j t) b q = (gate j (b j) - loss q j) * shifted t b q :=
      prod_insert hj
    have hr' : Mix p (insert j t) (shifted (insert j t) b q - leading (insert j t) b q) := by
      rw [e, leading_insert hj]
      convert (push hr).add (skip hd) using 1
      ring
    refine ⟨hr', ?_, ?_⟩
    · rw [law_insert hj, e]
      convert (push hd).add (skip hx) using 1
      ring
    · simpa using hr'.add (hk (insert j t) (Subset.refl _))

/-- The share used to cover each of the negative first-order coefficients. -/
def rebate (b u : I → ℝ) (i : I) : ℝ := (1 - b i) * u i

theorem leading_identity (s : Finset I) (b u : I → ℝ) :
    leading s b (rebate b u) =
      (1 - ∑ i ∈ s, u i) • law s b +
      ∑ i ∈ s, (u i * b i) • (gate i 1 * law (s.erase i) b) := by
  have e (i) (hi : i ∈ s) :
      loss (rebate b u) i * law (s.erase i) b =
        u i • law s b - (u i * b i) • (gate i 1 * law (s.erase i) b) := by
    have hb : law s b = gate i (b i) * law (s.erase i) b :=
      (mul_prod_erase s (fun j => gate j (b j)) hi).symm
    rw [hb]
    ext w
    simp only [loss, rebate, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gate]
    by_cases h : w i = true <;> simp [bit, h] <;> ring
  rw [leading, sum_congr rfl e, sum_sub_distrib, ← sum_smul, sub_smul, one_smul]
  abel

theorem leading_mix {u : I → ℝ} (hb : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 ∧ b j ≤ p j)
    (hu : ∀ j ∈ s, 0 ≤ u j) (hs : ∑ j ∈ s, u j ≤ 1) :
    Mix p s (leading s b (rebate b u)) := by
  rw [leading_identity]
  refine .add (.scale _ (sub_nonneg.mpr hs) (.atom _ ⟨?_, ?_⟩)) (.sum _ _ ?_)
  · exact fun j hj => ⟨(hb j hj).1, (hb j hj).2.1⟩
  · exact fun j hj _ _ h => (not_lt_of_ge (hb j hj).2.2 h).elim
  · intro j hj
    refine .scale _ (mul_nonneg (hu j hj) (hb j hj).1) ?_
    have e : gate j 1 * law (s.erase j) b = law s (Function.update b j 1) := by
      simpa [insert_erase hj] using (law_update (notMem_erase j s) b 1).symm
    rw [e]
    refine .atom _ ⟨?_, ?_⟩
    · intro k hk
      by_cases h : k = j
      · simp [h]
      · rw [Function.update_of_ne h]; exact ⟨(hb k hk).1, (hb k hk).2.1⟩
    · have hf (k) (hk : k ∈ s) (h : p k < Function.update b j 1 k) : k = j := by
        by_contra h'
        rw [Function.update_of_ne h'] at h
        exact not_lt_of_ge (hb k hk).2.2 h
      exact fun k hk l hl h1 h2 => (hf k hk h1).trans (hf l hl h2).symm

omit [DecidableEq I] in
theorem shifted_mix {u : I → ℝ} (hb : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 ∧ b j ≤ p j)
    (hu : ∀ j ∈ s, 0 ≤ u j) (hs : ∑ j ∈ s, u j ≤ 1) :
    Mix p s (shifted s b (rebate b u)) := by
  classical
  have hp (j) (hj : j ∈ s) := (hb j hj).1.trans (hb j hj).2.2
  have hr (j) (hj : j ∈ s) : 0 ≤ rebate b u j :=
    mul_nonneg (sub_nonneg.mpr (hb j hj).2.1) (hu j hj)
  refine (remainder_mix hp hb hr ?_).2.2
  intro t ht
  exact leading_mix (fun j h => hb j (ht h)) (fun j h => hu j (ht h))
    ((sum_le_sum_of_subset_of_nonneg ht (fun j h _ => hu j h)).trans hs)

end CHSH.Detector
