module
public import LeanSmallProblems.CHSH.SharedReverse
public import Mathlib.Analysis.Convex.Birkhoff

/-! # Sampling one neighbor per setting with deterministic load bounds

An arbitrary row stochastic matrix can be sampled by a random function.
All the marginals are retained while every destination has a simultaneous
capacity, and the sum of these capacities is at most twice the vertex count.
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace CHSH.Quantum.Shared.Load

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def block (a : V → W → ℝ) : Matrix (V ⊕ W) (V ⊕ W) ℝ :=
  Matrix.of fun i j => match i, j with
  | .inl _, .inl _ => 0
  | .inl x, .inr y => a x y
  | .inr y, .inl x => a x y
  | .inr y, .inr z => if y = z then 1 - ∑ x, a x y else 0

omit [DecidableEq V] [Fintype W] in
lemma block_symm (a : V → W → ℝ) (i j : V ⊕ W) : block a i j = block a j i := by
  cases i <;> cases j <;> simp only [block, of_apply]
  split_ifs <;> grind

lemma block_mem {a : V → W → ℝ} (pos : ∀ x y, 0 ≤ a x y)
    (row : ∀ x, ∑ y, a x y = 1) (col : ∀ y, ∑ x, a x y ≤ 1) :
    block a ∈ doublyStochastic ℝ (V ⊕ W) := by
  have hr (i : V ⊕ W) : ∑ j, block a i j = 1 := by
    rw [Fintype.sum_sum_type]
    cases i with
    | inl x => simp [block, row x]
    | inr y => simp [block]
  refine mem_doublyStochastic_iff_sum.mpr ⟨?_, hr, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp only [block, of_apply, pos, le_refl]
    split
    · exact sub_nonneg.mpr (col _)
    · exact le_rfl
  · intro j
    simpa only [fun i => block_symm a i j] using hr j

/-- A positive permutation never sends a genuine row to an unused block. -/
theorem injection {a : V → W → ℝ} (pos : ∀ x y, 0 ≤ a x y)
    (row : ∀ x, ∑ y, a x y = 1) (col : ∀ y, ∑ x, a x y ≤ 1) :
    ∃ w : Equiv.Perm (V ⊕ W) → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ = 1) ∧
      (∀ σ, 0 < w σ → ∀ i, ∃ j, σ (.inl i) = .inr j) ∧
      ∀ i j, ∑ σ, (if σ (.inl i) = .inr j then w σ else 0) = a i j := by
  obtain ⟨w, hw, ht, e⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (block_mem pos row col)
  have prob (i : V) (b : V ⊕ W) :
      ∑ σ, (if σ (.inl i) = b then w σ else 0) = block a (.inl i) b := by
    have f := congrArg (fun M : Matrix (V ⊕ W) (V ⊕ W) ℝ => M (.inl i) b) e
    simpa [Matrix.sum_apply, Equiv.toPEquiv_apply, mul_ite, eq_comm] using f
  refine ⟨w, hw, ht, ?_, fun i j => prob i (.inr j)⟩
  intro σ hs i
  cases e' : σ (.inl i) with
  | inr y => exact ⟨y, rfl⟩
  | inl y =>
    have he : ∑ τ, (if τ (.inl i) = .inl y then w τ else 0) = 0 := prob i _
    have bad := (sum_eq_zero_iff_of_nonneg (fun τ _ =>
      show 0 ≤ (if τ (.inl i) = .inl y then w τ else 0) by split <;> simp [hw])).mp
        he σ (mem_univ _)
    simp [e', hs.ne'] at bad

omit [DecidableEq V] in
lemma capacities {p : V → V → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, ∑ j, p i j = 1) :
    ∃ c : V → ℕ, (∀ i, 0 < c i) ∧ (∀ j, ∑ i, p i j ≤ c j) ∧
      ∑ j, c j ≤ 2 * Fintype.card V := by
  let c (j : V) := ⌊∑ i, p i j⌋₊ + 1
  refine ⟨c, fun _ => Nat.succ_pos _, fun j => ?_, ?_⟩
  · simpa only [c, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (∑ i, p i j)).le
  have e (j : V) : (c j : ℝ) ≤ (∑ i, p i j) + 1 := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    gcongr; exact Nat.floor_le (sum_nonneg fun i _ => hp i j)
  have t := sum_le_sum (s := univ) fun j _ => e j
  rw [sum_add_distrib, sum_comm (s := (univ : Finset V)) (f := fun j i => p i j)] at t
  simp only [hr, sum_const, card_univ, nsmul_eq_mul, mul_one, ← two_mul] at t
  exact_mod_cast t

/-- A lottery on functions with exact row marginals and deterministic
simultaneous column capacities. -/
theorem sample {p : V → V → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, ∑ j, p i j = 1) :
    ∃ (c : V → ℕ) (w : (V → V) → ℝ), (∑ j, c j ≤ 2 * Fintype.card V) ∧
      (∀ f, 0 ≤ w f) ∧ (∑ f, w f = 1) ∧
      (∀ f, 0 < w f → ∀ j, (univ.filter fun i => f i = j).card ≤ c j) ∧
      ∀ i j, ∑ f, (if f i = j then w f else 0) = p i j := by
  classical
  obtain ⟨c, hc, hcol, hb⟩ := capacities hp hr
  let W := Σ j, Fin (c j)
  let a : V → W → ℝ := fun i y => p i y.1 / c y.1
  have group (i j : V) : ∑ b : Fin (c j), a i ⟨j, b⟩ = p i j := by
    have h : (c j : ℝ) ≠ 0 := by exact_mod_cast (hc j).ne'
    simp [a, mul_div_cancel₀ _ h]
  have row (i : V) : ∑ y, a i y = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [group, hr]
  have col (y : W) : ∑ i, a i y ≤ 1 := by
    unfold a
    rw [← sum_div]
    exact (div_le_one (by exact_mod_cast hc y.1 : 0 < (c y.1 : ℝ))).mpr (hcol _)
  obtain ⟨q, hq, tq, valid, prob⟩ := injection
    (a := a) (fun i y => div_nonneg (hp _ _) (by positivity)) row col
  let F := fun (σ : Equiv.Perm (V ⊕ W)) (i : V) => (σ (.inl i)).elim id Sigma.fst
  have cap (σ) (hs : 0 < q σ) (j : V) :
      (univ.filter fun i => F σ i = j).card ≤ c j := by
    let r : V → V ⊕ W := fun i => σ (.inl i)
    have hsub : (univ.filter fun i => F σ i = j).image r ⊆
        univ.image (fun b : Fin (c j) => (Sum.inr ⟨j, b⟩ : V ⊕ W)) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      obtain ⟨⟨k, b⟩, e⟩ := valid σ hs i
      have eq : k = j := by simpa [F, e] using (mem_filter.mp hi).2
      subst k
      exact mem_image.mpr ⟨b, mem_univ _, e.symm⟩
    have hinj : Function.Injective r := σ.injective.comp Sum.inl_injective
    have t := (card_le_card hsub).trans card_image_le
    simpa [card_image_of_injective _ hinj] using t
  let w := fun f => ∑ σ, if F σ = f then q σ else 0
  have reduce (g : (V → V) → ℝ) : ∑ f, w f * g f = ∑ σ, q σ * g (F σ) := by
    simp only [w, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  refine ⟨c, w, hb, fun f => sum_nonneg fun σ _ => by split <;> simp [hq], ?_, ?_, ?_⟩
  · simpa [tq] using reduce (fun _ => 1)
  · intro f hf j
    by_contra h
    have z : w f = 0 := by
      refine sum_eq_zero fun σ _ => ?_
      split
      next e =>
        exact le_antisymm (le_of_not_gt fun hs => h (e ▸ cap σ hs j)) (hq σ)
      · rfl
    exact hf.ne' z
  · intro i j
    have e := reduce (fun f => if f i = j then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, ← group i j]
    simp_rw [← prob]
    rw [sum_comm (s := (univ : Finset (Fin (c j))))]
    refine sum_congr rfl fun σ _ => ?_
    rcases (hq σ).eq_or_lt with hz | hz
    · simp [← hz]
    obtain ⟨⟨k, b⟩, h⟩ := valid σ hz i
    by_cases hk : k = j
    · subst k
      simp [F, h, W]
    · simp [F, h, hk, W]

/-- On a weighted core, even asymmetric accuracy budgets only enter through
the larger endpoint budget, used on the less accurately predicted end. -/
theorem core {e : V → V → ℝ} {d : ℝ} (hd : 0 < d) (pos : ∀ i j, 0 ≤ e i j)
    (diag : ∀ i, e i i = 0) (heavy : ∀ i, d ≤ ∑ j, e i j) :
    ∃ (c : V → ℕ) (w : (V → V) → ℝ), (∑ j, c j ≤ 2 * Fintype.card V) ∧
      (∀ f, 0 ≤ w f) ∧ (∑ f, w f = 1) ∧
      (∀ f, 0 < w f → ∀ j, f j ≠ j ∧ (univ.filter fun i => f i = j).card ≤ c j) ∧
      ∀ i j, (∑ f, if f i = j then w f else 0) * d ≤ e i j := by
  let p := fun i j => e i j / ∑ k, e i k
  have s i := hd.trans_le (heavy i)
  have hp i j : 0 ≤ p i j := div_nonneg (pos i j) (s i).le
  have hr i : ∑ j, p i j = 1 := by
    unfold p
    rw [← sum_div, div_self (s i).ne']
  obtain ⟨c, w, hb, hw, ht, hc, h⟩ := sample hp hr
  refine ⟨c, w, hb, hw, ht, ?_, ?_⟩
  · intro f hf j
    refine ⟨?_, hc f hf j⟩
    intro bad
    have z := h j j
    rw [show p j j = 0 by simp [p, diag]] at z
    have t := (sum_eq_zero_iff_of_nonneg (fun g _ => show 0 ≤
      (if g j = j then w g else 0) by split <;> simp [hw])).mp z f (mem_univ _)
    simp [bad, hf.ne'] at t
  · intro i j
    rw [h]
    refine (mul_le_mul_of_nonneg_left (heavy i) (hp i j)).trans_eq ?_
    exact div_mul_cancel₀ _ (s i).ne'

end CHSH.Quantum.Shared.Load
