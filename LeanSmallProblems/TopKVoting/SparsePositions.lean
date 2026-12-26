module

public import LeanSmallProblems.TopKVoting.SparseBlock

/-! # A weighted position bound without a common order

On every ballot extend the order to all names by putting the omitted
ones last. Compare the mean midpoint of a name to the average over
all names forced to be later whenever it is present. The argument
also works with a different tie pattern on every ballot.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePositions

variable {A V : Type} [Fintype A] [Fintype V] (x : A → ℝ) (w : V → ℝ)

def before (i j : ℕ) : ℝ := if i < j then 2 else if i = j then 1 else 0

lemma both (i j : ℕ) : before i j + before j i = 2 := by
  unfold before
  split_ifs <;> norm_num1
  all_goals omega

lemma range_before (i j : ℕ) : 0 ≤ before i j ∧ before i j ≤ 2 := by
  unfold before
  split_ifs <;> norm_num

def pos (k : A → ℕ) (S : Finset A) (a : A) :=
  ∑ j ∈ S, x j * before (k j) (k a)

omit [Fintype A] in
lemma midpoint (k : A → ℕ) (S : Finset A) :
    ∑ a ∈ S, x a * pos x k S a = (∑ a ∈ S, x a)^2 := by
  unfold pos
  have h : (∑ a ∈ S, ∑ j ∈ S, x a * (x j * before (k j) (k a))) +
      (∑ j ∈ S, ∑ a ∈ S, x a * (x j * before (k j) (k a))) =
      2 * (∑ a ∈ S, x a)^2 := by
    rw [sq,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    linear_combination x a * x j * both (k j) (k a)
  rw [sum_comm] at h
  simp only [mul_sum]
  rw [sum_comm]
  linarith only [h]

lemma pos_bounds (k : A → ℕ) (a : A) (hx : ∀ a, 0 ≤ x a) :
    pos x k univ a + x a ≤ 2 * ∑ j, x j := by
  classical
  rw [mul_sum,← le_sub_iff_add_le',pos,← sum_sub_distrib]
  have h (j : A) : 0 ≤ 2 * x j - x j * before (k j) (k a) := by
    nlinarith only [hx j,(range_before (k j) (k a)).2]
  simpa only [before,lt_self_iff_false,ite_false,ite_true,mul_one,two_mul,add_sub_cancel_right]
    using single_le_sum (s := univ) (fun j _ => h j) (mem_univ a)

lemma later (k : A → ℕ) (S : Finset A) (a b : A) (hx : ∀ a, 0 ≤ x a)
    (hl : ∀ j ∈ S, k a < k j) (hb : b ∈ S) :
    pos x k S b + pos x k univ a + x a ≤ pos x k univ b := by
  classical
  have h (j : A) : (if j ∈ S then x j * before (k j) (k b) else 0) +
      x j * before (k j) (k a) + (if j = a then x j else 0) ≤ x j * before (k j) (k b) := by
    have hk := hl b hb
    by_cases he : j ∈ S
    · have hj := hl j he
      have hn : j ≠ a := fun eq => by subst j; omega
      simp [he,hn,before,not_lt.mpr hj.le,hj.ne']
    rw [ite_eq_right he]
    by_cases hj : j = a
    · subst j
      simp [before,hk,mul_two]
    rw [ite_eq_right hj,zero_add,add_zero]
    apply mul_le_mul_of_nonneg_left _ (hx j)
    unfold before
    split_ifs <;> norm_num1
    all_goals omega
  have hh := sum_le_sum (s := univ) fun j _ => h j
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hh
  simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,pos] using hh

lemma anywhere (k : A → ℕ) (S : Finset A) (a b : A) (hx : ∀ a, 0 ≤ x a) :
    pos x k S b + pos x k univ a + x a ≤ pos x k univ b + 2 * ∑ j, x j := by
  rw [add_assoc]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun j _ _ => mul_nonneg (hx j) (range_before _ _).1)) (pos_bounds x _ _ hx)

variable (key : V → A → ℕ) (act : V → A → Prop) [∀ i a, Decidable (act i a)]

def mean (a : A) := ∑ i, w i * pos x (key i) univ a
def load (a : A) := ∑ i, w i * if act i a then 1 else 0

lemma compare (hx : ∀ a, 0 ≤ x a) (hw : ∀ i, 0 ≤ w i) (a : A) (S : Finset A)
    (late : ∀ i, act i a → ∀ b ∈ S, key i a < key i b) :
    (∑ i, w i) * ((∑ j ∈ S, x j)^2 + (∑ j ∈ S, x j) * x a) +
      (∑ j ∈ S, x j) * mean x w key a ≤
    (∑ b ∈ S, x b * mean x w key b) + (∑ j ∈ S, x j) *
      (2 * (∑ j, x j) * ((∑ i, w i) - load w act a)) := by
  let D := ∑ j ∈ S, x j
  let X := ∑ j, x j
  have hi (i : V) : D^2 + D * x a + D * pos x (key i) univ a ≤
      (∑ b ∈ S, x b * pos x (key i) univ b) +
        D * (2 * X * (1 - if act i a then 1 else 0)) := by
    have hb (b : A) (h : b ∈ S) : pos x (key i) S b + pos x (key i) univ a + x a ≤
        pos x (key i) univ b + 2 * X * (1 - if act i a then 1 else 0) := by
      by_cases he : act i a
      · simpa only [ite_eq_left he,sub_self,mul_zero,add_zero] using
          later x (key i) S a b hx (late i he) h
      simpa only [ite_eq_right he,sub_zero,mul_one,X] using anywhere x (key i) S a b hx
    have h := sum_le_sum fun b h => mul_le_mul_of_nonneg_left (hb b h) (hx b)
    simp only [mul_add,sum_add_distrib,← sum_mul,midpoint] at h
    unfold D
    linarith only [h]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
  have he : (∑ i, w i * ∑ b ∈ S, x b * pos x (key i) univ b) =
      ∑ b ∈ S, x b * mean x w key b := by
    simp only [mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [mul_add,sum_add_distrib,← sum_mul,he] at h
  have ha : (∑ i, w i * (D * pos x (key i) univ a)) = D * mean x w key a := by
    simp only [mean,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hf : (∑ i, w i * (D * (2 * X * (1 - if act i a then 1 else 0)))) =
      D * (2 * X * ((∑ i, w i) - load w act a)) := by
    unfold load
    rw [show (∑ i, w i) - ∑ i, w i * (if act i a then (1:ℝ) else 0) =
        ∑ i, (w i - w i * (if act i a then (1:ℝ) else 0)) by rw [sum_sub_distrib]]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ha,hf] at h
  unfold D X at h
  linarith only [h]

theorem last_estimate (hx : ∀ a, 0 ≤ x a) (hw : ∀ i, 0 ≤ w i) (a : A) (S : Finset A)
    (late : ∀ i, act i a → ∀ b ∈ S, key i a < key i b)
    (hmax : ∀ b, 0 < x b → mean x w key b ≤ mean x w key a)
    (hp : 0 < ∑ b ∈ S, x b) :
    (∑ i, w i) * ((∑ j ∈ S, x j) + x a) ≤
      2 * (∑ j, x j) * ((∑ i, w i) - load w act a) := by
  have hb : ∑ b ∈ S, x b * mean x w key b ≤ (∑ b ∈ S, x b) * mean x w key a := by
    rw [sum_mul]
    refine sum_le_sum fun b _ => ?_
    rcases (hx b).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hmax _ h) h.le
  apply le_of_mul_le_mul_left _ hp
  linarith only [compare x w key act hx hw a S late,hb]

lemma scalar {X W D h t : ℝ} (hd : 0 < D) (hd' : D < X) (hw : W ≤ 2 * h)
    (ht : h + (X - D) ≤ t) (hl : W * D ≤ 2 * X * (W - t)) : X ≤ W - h := by
  by_contra! he
  have hx := hd.trans hd'
  have hc : 0 < 2 * X * (X - (W - h)) :=
    mul_pos (by positivity) (sub_pos.mpr he)
  have hp := mul_le_mul_of_nonneg_left ht hx.le
  rcases le_or_gt (2 * X) W with hu|hu
  · linarith only [hp,hc,hl,mul_le_mul_of_nonneg_right hu hd.le]
  linarith only [hp,hl,mul_le_mul_of_nonneg_right hw hx.le,
    mul_lt_mul_of_pos_left hd' (sub_pos.mpr hu)]

/-- A family of names in a voter region of mass at most twice h.
All but the forced successors of a must fit in its load minus h.
There is no common priority, intersection or acyclicity assumption. -/
theorem small_region (h : ℝ) (hx : ∀ a, 0 ≤ x a) (hw : ∀ i, 0 ≤ w i)
    (hn : ∃ a, 0 < x a) (hW : ∑ i, w i ≤ 2 * h)
    (F : A → Finset A) (irref : ∀ a, a ∉ F a)
    (late : ∀ a, 0 < x a → ∀ i, act i a → ∀ b ∈ F a, key i a < key i b)
    (fee : ∀ a, 0 < x a → h + ((∑ b, x b) - ∑ b ∈ F a, x b) ≤ load w act a) :
    ∑ b, x b ≤ (∑ i, w i) - h := by
  classical
  have hs : (univ.filter fun b => 0 < x b).Nonempty :=
    hn.imp fun b hb => mem_filter.mpr ⟨mem_univ b,hb⟩
  obtain ⟨a,ha,hm⟩ := exists_max_image _ (mean x w key) hs
  have hp := (mem_filter.mp ha).2
  have hd : ∑ b ∈ F a, x b < ∑ b, x b := by
    have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (insert a (F a)))
      (f := x) (fun b _ _ => hx b)
    rw [sum_insert (irref a)] at hle
    linarith
  rcases (sum_nonneg (s := F a) fun b _ => hx b).eq_or_lt with hz|hz
  · have hle : load w act a ≤ ∑ i, w i :=
      sum_le_sum fun i _ => by split <;> simp [hw]
    linarith only [fee a hp,hz,hle]
  have he := last_estimate x w key act hx hw a (F a) (late a hp)
    (fun b hb => hm b (mem_filter.mpr ⟨mem_univ b,hb⟩)) hz
  exact scalar hz hd hW (fee a hp) ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le)
    (sum_nonneg fun i _ => hw i)).trans he)

end TopKVoting.SparsePositions
