module
public import LeanSmallProblems.CHSH.SharedBoxRadius

/-! # The cycle mechanism for suppressing the marginal price

All identities use real counts. An overlapping family of intervals
supplies one common price against arbitrary zero-sum marginal moves. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.BoxPrice

variable {A : Type*}

theorem center [Finite A] [Nonempty A] (w N : A → ℝ)
    (h : ∀ i j, w i - w j ≤ N i + N j) :
    ∃ c : ℝ, ∀ i, |w i - c| ≤ N i := by
  let _ := Fintype.ofFinite A
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => w i - N i) univ_nonempty
  refine ⟨w a - N a, fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [h a i]
  linarith [ha i (mem_univ i)]

theorem charge [Fintype A] (w N v : A → ℝ)
    (h : ∀ i j, w i - w j ≤ N i + N j) (hv : ∑ i, v i = 0) :
    -(∑ i, w i * v i) ≤ ∑ i, N i * |v i| := by
  cases isEmpty_or_nonempty A with
  | inl _ => simp
  | inr h' =>
    obtain ⟨c,hc⟩ := center w N h
    have h0 (i : A) : -(w i * v i) + c * v i ≤ N i * |v i| := by
      rw [show -(w i * v i) + c * v i = -((w i - c) * v i) by ring]
      apply (neg_le_abs _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
    simpa only [sum_add_distrib, sum_neg_distrib, ← mul_sum, hv, mul_zero, add_zero] using
      sum_le_sum (s := univ) fun i _ => h0 i

variable (s : Finset A) (d : A → ℝ)

theorem lower_sum (hd : ∀ i ∈ s, 2 ≤ d i) :
    (s.card : ℝ) ≤ ∑ i ∈ s, (d i - 1) := by
  have h := sum_le_sum (s := s) (f := fun _ => (1 : ℝ))
    (g := fun i => d i - 1) fun i hi => by linarith [hd i hi]
  simpa using h

theorem prod_linear (hd : ∀ i ∈ s, 2 ≤ d i) :
    1 + (∑ i ∈ s, (d i - 1)) ≤ ∏ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hi' := hd i (mem_insert_self _ _)
    have ht : ∀ j ∈ t, 2 ≤ d j := fun j hj => hd j (mem_insert_of_mem hj)
    have h0 : 0 ≤ ∑ j ∈ t, (d j - 1) :=
      sum_nonneg fun j hj => by linarith [ht j hj]
    rw [sum_insert hi, prod_insert hi]
    nlinarith [mul_le_mul_of_nonneg_left (ih ht) (by linarith : 0 ≤ d i)]

theorem prod_twice (hd : ∀ i ∈ s, 2 ≤ d i) (hn : 2 ≤ s.card) :
    2 * (∑ i ∈ s, (d i - 1)) ≤ ∏ i ∈ s, d i := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  have hz : 1 ≤ (↑(s.erase i).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (s.erase i).card by rw [card_erase_of_mem hi]; omega)
  have ht : ∀ j ∈ s.erase i, 2 ≤ d j := fun j hj => hd j (mem_of_mem_erase hj)
  have h0 := hz.trans (lower_sum (s.erase i) d ht)
  have h1 := prod_linear (s.erase i) d ht
  rw [← sum_erase_add _ _ hi, ← prod_erase_mul _ _ hi]
  nlinarith [hd i hi, mul_le_mul_of_nonneg_right h1 (by linarith [hd i hi] : 0 ≤ d i)]

theorem prod_three (hd : ∀ i ∈ s, 2 ≤ d i) (hn : 3 ≤ s.card) :
    1 + 2 * (∑ i ∈ s, (d i - 1)) ≤ ∏ i ∈ s, d i := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  have hz : 2 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  have ht : ∀ j ∈ s.erase i, 2 ≤ d j := fun j hj => hd j (mem_of_mem_erase hj)
  have h0 := (show 2 ≤ (↑(s.erase i).card : ℝ) by exact_mod_cast hz).trans
    (lower_sum (s.erase i) d ht)
  have h1 := prod_twice (s.erase i) d ht hz
  rw [← sum_erase_add _ _ hi, ← prod_erase_mul _ _ hi]
  nlinarith [hd i hi, mul_le_mul_of_nonneg_right h1 (by linarith [hd i hi] : 0 ≤ d i)]

def weight (t : Finset A) := ∑ i ∈ t, (d i - 1)
def counts (t : Finset A) := (∏ i ∈ s, d i) - 1 - ∑ i ∈ t, d i

/-- Three or more other coordinates. The same centering constant works
even if different cyclic lines use the same letter. -/
theorem many_center (hd : ∀ i ∈ s, 2 ≤ d i) (hn : 3 ≤ s.card)
    (t : Finset A) (ht : t ⊆ s) :
    |weight d t - ((∏ i ∈ s, d i) - 1) / 2| ≤ counts s d t / 2 := by
  have h1 : (∑ i ∈ t, d i) ≤ 2 * (∑ i ∈ t, (d i - 1)) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by linarith [hd i (ht hi)]
  have h2 : (∑ i ∈ t, (d i - 1)) ≤ ∑ i ∈ s, (d i - 1) :=
    sum_le_sum_of_subset_of_nonneg ht fun i hi _ => by linarith [hd i hi]
  unfold weight counts
  rw [abs_le]
  constructor <;> linarith [prod_three s d hd hn]

/-- Two other coordinates. Their lines must use distinct letters. -/
theorem two_center (hd : ∀ i ∈ s, 2 ≤ d i) (hn : s.card = 2)
    (t : Finset A) (ht : t ⊆ s) (ht' : t.card ≤ 1) :
    |weight d t - ((∏ i ∈ s, d i) - 1) / 3| ≤ counts s d t / 3 := by
  classical
  unfold weight counts
  by_cases h : t.card = 0
  · simp only [card_eq_zero.mp h, sum_empty, zero_sub, abs_neg]
    have h1 : 0 ≤ ∑ i ∈ s, (d i - 1) := sum_nonneg fun i hi => by linarith [hd i hi]
    have h' : 0 ≤ ((∏ i ∈ s, d i) - 1) / 3 := by linarith [prod_linear s d hd]
    rw [abs_of_nonneg h', sub_zero]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : t.card = 1)
  have hi := ht (mem_singleton_self i)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (s.erase i).card = 1 by
    rw [card_erase_of_mem hi, hn])
  have hjs : j ∈ s := mem_of_mem_erase (by rw [hj]; exact mem_singleton_self _)
  rw [← prod_erase_mul _ _ hi, hj, prod_singleton, sum_singleton, sum_singleton, abs_le]
  constructor <;> nlinarith [hd i hi, hd j hjs]

variable {B : Type*} [Fintype B]

/-- Per-column cancellation behind the price equality. The sets t b
specify the lines fixed at letter b, omitting the line free in this column. -/
theorem cycle_charge (hd : ∀ i ∈ s, 2 ≤ d i) (hn : 2 ≤ s.card) (t : B → Finset A)
    (ht : ∀ b, t b ⊆ s) (ht' : s.card = 2 → ∀ b, (t b).card ≤ 1)
    (v : B → ℝ) (hv : ∑ b, v b = 0) :
    -(∑ b, weight d (t b) * v b) ≤
      ∑ b, (((s.card : ℝ) - 1) / (s.card + 1) * counts s d (t b)) * |v b| := by
  apply charge _ _ _ _ hv
  intro i j
  by_cases h : s.card = 2
  · have ha := abs_le.mp (two_center s d hd h (t i) (ht i) (ht' h i))
    have hb := abs_le.mp (two_center s d hd h (t j) (ht j) (ht' h j))
    rw [h]
    push_cast
    linarith
  have hn' : 3 ≤ s.card := by omega
  have h3 : (3 : ℝ) ≤ s.card := by exact_mod_cast hn'
  have hc : (1 : ℝ) / 2 ≤ ((s.card : ℝ) - 1) / (s.card + 1) := by
    rw [le_div_iff₀ (by positivity : 0 < (s.card : ℝ) + 1)]
    linarith
  have hh (b : B) := many_center s d hd hn' (t b) (ht b)
  apply le_trans (b := (1 : ℝ) / 2 * counts s d (t i) + 1 / 2 * counts s d (t j))
  · linarith [(abs_le.mp (hh i)).2, (abs_le.mp (hh j)).1]
  have h0 (b : B) : 0 ≤ counts s d (t b) := by
    have := (abs_nonneg _).trans (hh b)
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_right hc (h0 i)) (mul_le_mul_of_nonneg_right hc (h0 j))

end CHSH.Quantum.Shared.BoxPrice
