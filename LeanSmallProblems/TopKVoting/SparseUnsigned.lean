module

public import LeanSmallProblems.TopKVoting.SparseMasks
public import LeanSmallProblems.TopKVoting.SparseWeightCase

/-! # Every nonnegative-reserve test can pass despite strict high coverage -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseUnsigned
open SparseMasks SparseWitness

def flag (u : V → ℝ) (b : B) := SparseWitness.hit u 186 (tile b)

lemma bit (u : V → ℝ) (b : B) : flag u b = 0 ∨ flag u b = 1 := by
  unfold flag SparseWitness.hit
  split <;> simp

lemma cap {u : V → ℝ} {b : B} (hb : flag u b = 1) :
    ∑ i ∈ tile b, u i ≤ 186 := by
  by_contra he
  simp [flag,SparseWitness.hit,he] at hb

def gross (u : V → ℝ) := ∑ b, q b * flag u b

lemma raw (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, u i ≤ w i) :
    gross u ≤ bill w u := by
  have ha := @cap u 0
  have hb := @cap u 1
  have hc := @cap u 2
  have hd := @cap u 3
  have he := @cap u 4
  have hf := @cap u 5
  have hg := @cap u 6
  have hj := @cap u 7
  have hk := @cap u 8
  norm_num [tile,sum_insert] at ha hb hc hd he hf hg hj hk
  have h0 := hu 1
  norm_num [w,V,Fin.forall_fin_succ] at hw
  have hh := SparseWeightCase.bound _ _ _ _ _ _ _ _ _ (bill w u)
    (bit u 0) (bit u 1) (bit u 2) (bit u 3) (bit u 4) (bit u 5) (bit u 6) (bit u 7) (bit u 8)
  suffices hs : 10*flag u 0 + 64*flag u 1 + 54*flag u 2 + 10*flag u 3 + 20*flag u 4 +
      64*flag u 5 + 10*flag u 6 + 10*flag u 7 + 10*flag u 8 ≤ bill w u by
    simpa [gross,q,B,Fin.sum_univ_succ,add_assoc] using hs
  apply hh
  all_goals norm_num [bill,total,w,V,Fin.sum_univ_succ]
  · linarith
  · intro h₁; linarith [ha h₁]
  · intro h₁; linarith [hc h₁]
  · intro h₁; linarith [hf h₁]
  · intro h₁ h₂ h₃; linarith [ha h₁,hc h₂,hf h₃]
  · intro h₁ h₂ h₃; linarith [hb h₁,hc h₂,hf h₃]
  · intro h₁ h₂ h₃; linarith [ha h₁,hc h₂,hj h₃]
  · intro h₁ h₂ h₃; linarith [ha h₁,he h₂,hf h₃]
  · intro h₁ h₂ h₃ h₄; linarith [hb h₁,hd h₂,he h₃,hf h₄]
  · intro h₁; linarith [hb h₁]
  · intro h₁ h₂; linarith [hb h₁,hk h₂]
  · intro h₁; linarith [he h₁]
  · intro h₁ h₂; linarith [he h₁,hg h₂]
  · intro h₁; linarith [hd h₁]
  · intro h₁ h₂; linarith [hd h₁,hj h₂]
  · intro h₁; linarith [hg h₁]
  · intro h₁; linarith [hj h₁]
  · intro h₁; linarith [hk h₁]
  intro h₁ h₂ h₃
  linarith [hg h₁,hj h₂,hk h₃]


lemma gross_gap (u : V → ℝ) : gross u = 0 ∨ 10 ≤ gross u := by
  have hn (b : B) : 0 ≤ q b * flag u b := by
    rcases bit u b with he|he
    · simp [he]
    rw [he,mul_one]
    fin_cases b <;> norm_num [q]
  by_cases h : ∀ b, flag u b = 0
  · left; simp [gross,h]
  push Not at h
  obtain ⟨b,hb⟩ := h
  right
  refine le_trans ?_ (single_le_sum (f:=fun c => q c * flag u c) (fun c _ => hn c) (mem_univ b))
  rw [(bit u b).resolve_left hb,mul_one]
  fin_cases b <;> norm_num [q]

def extra (u : V → ℝ) := ∑ j, 1/40 * SparseWitness.hit u 186 (mark j)

lemma extra_le (u : V → ℝ) : extra u ≤ 1/10 := by
  refine le_trans (b:=(∑ _ : J, (1:ℝ)/40)) (sum_le_sum fun j _ => ?_) ?_
  · unfold SparseWitness.hit
    split <;> norm_num
  norm_num [J]

lemma extra_gap (u : V → ℝ) (hw : ∀ i, u i ≤ w i) :
    extra u = 0 ∨ 1 ≤ bill w u := by
  by_cases h : ∀ j, SparseWitness.hit u 186 (mark j) = 0
  · left; simp [extra,h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have ht : ∑ i ∈ mark j, u i ≤ 186 := by
    by_contra he
    simp [SparseWitness.hit,he] at hj
  right
  have hd := sum_le_sum_of_subset_of_nonneg (f:=fun i => w i-u i)
    (subset_univ (mark j)) fun i _ _ => sub_nonneg.mpr (hw i)
  rw [sum_sub_distrib,sum_sub_distrib,sizes] at hd
  unfold bill
  linarith only [hd,ht]

theorem all_nonnegative (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, u i ≤ w i) :
    (∑ a, x a * SparseWitness.hit u 186 (S a)) ≤ bill w u := by
  have hs : (∑ a, x a * SparseWitness.hit u 186 (S a)) = extra u + 99/100 * gross u := by
    simp only [x,S,A,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      extra,gross,flag,mul_sum,mul_assoc]
  rw [hs]
  have hc := raw u hu hw
  have he := extra_le u
  rcases gross_gap u with h0|ht
  · rcases extra_gap u hw with hz|hb <;> linarith
  linarith

theorem signed_fails :
    bill w (r 0) < ∑ a, x a * SparseWitness.hit (r 0) 186 (S a) := by
  have ht : (∑ b, q b * flag (r 0) b) = 252 := by
    simp only [B,Fin.sum_univ_succ]
    norm_num [flag,SparseWitness.hit,q,tile,r,sum_insert]
  have he : 0 ≤ extra (r 0) := by
    refine sum_nonneg fun j _ => ?_
    unfold SparseWitness.hit
    split <;> norm_num
  have hs : (∑ a, x a * SparseWitness.hit (r 0) 186 (S a)) =
      extra (r 0) + 99/100 * gross (r 0) := by
    simp only [x,S,A,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      extra,gross,flag,mul_sum,mul_assoc]
  have hc : bill w (r 0) = 242 := by norm_num [bill,w,r,V,Fin.sum_univ_succ]
  rw [hc,hs,gross,ht]
  linarith only [he]

end TopKVoting.SparseUnsigned
