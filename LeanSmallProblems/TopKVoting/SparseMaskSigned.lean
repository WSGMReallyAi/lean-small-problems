module

public import LeanSmallProblems.TopKVoting.SparsePackingTest

/-! # A high cover passing even the signed reserve tests -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseMaskSigned
open SparseWitness SparsePairUnion

abbrev V := Fin 7
abbrev J := Fin 4
abbrev B := Fin 8
abbrev A := J ⊕ B

def w : V → ℝ := ![46,46,101,114,18,55,13]
def mark : J → Finset V := ![{0,4,5,6},{1,4,5,6},{2,4,6},{3,4}]
def tile : B → Finset V :=
  ![{2,3},{0,1,3,5},{1,3},{0,3},{0,1,2,5,6},{1,2},{0,2},{0,1,5}]
def S : A → Finset V := Sum.elim mark tile
def q : B → ℝ := ![48,38,10,10,42,8,8,8]
def x : A → ℝ := Sum.elim (fun _ => 1/100) (fun b => 199/200 * q b)

lemma wpos (i : V) : 0 < w i := by fin_cases i <;> norm_num [w]
lemma total : (∑ i, w i) = 393 := by norm_num [w,V,Fin.sum_univ_succ]
lemma xpos (a : A) : 0 < x a := by
  cases a with
  | inl j => norm_num [x]
  | inr b => fin_cases b <;> norm_num [x,q]

lemma covers (i : V) : ∃ j, i ∈ mark j := by
  revert i
  decide

lemma sizes (j : J) : (∑ i ∈ mark j, w i) = 132 := by
  fin_cases j <;> norm_num [mark,w,sum_insert]

lemma degrees (j : J) : avoid S x (mark j) = 6567/100 := by
  classical
  fin_cases j <;>
    norm_num [avoid,S,x,q,mark,tile,Fintype.sum_sum_type,Fin.sum_univ_succ,J,B,V,
      disjoint_insert_left,disjoint_singleton_left]

lemma high (j : J) : Heavy S w x 131 (.inl j) := by
  refine ⟨xpos _,?_⟩
  change SparseDescent.slope 131 (∑ i, w i) < 2 * avoid S x (mark j)
  rw [degrees,total]
  norm_num [SparseDescent.slope]

set_option maxHeartbeats 1100000 in
-- Splitting on the three large labels proves all remaining hit combinations at once.
theorem bound (a b c d e f g j t : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1)
    (hg : g = 0 ∨ g = 1) (hj : j = 0 ∨ j = 1)
    (ht : 0 ≤ t) (hu : a = 1 → 84 ≤ t) (hv : b = 1 → 130 ≤ t) (hw : e = 1 → 130 ≤ t)
    (h₁ : a = 1 → b = 1 → e = 1 → 172 ≤ t)
    (h₂ : a = 1 → c = 1 → d = 1 → e = 1 → 134 ≤ t)
    (h₃ : a = 1 → j = 1 → 100 ≤ t)
    (h₄ : c = 1 → 29 ≤ t) (h₅ : d = 1 → 29 ≤ t)
    (h₆ : c = 1 → g = 1 → 45 ≤ t) (h₇ : d = 1 → f = 1 → 45 ≤ t)
    (h₈ : f = 1 → 16 ≤ t) (h₉ : g = 1 → 16 ≤ t) (h₁₀ : j = 1 → 16 ≤ t)
    (h₁₁ : f = 1 → g = 1 → j = 1 → 24 ≤ t) :
    48*a + 38*b + 10*c + 10*d + 42*e + 8*f + 8*g + 8*j ≤ t := by
  have h₂₀ : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧ j ≤ 1 := by
    grind
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases he with he|he <;> grind

def flag (u : V → ℝ) (b : B) := SparseWitness.hit u 131 (tile b)

lemma bit (u : V → ℝ) (b : B) : flag u b = 0 ∨ flag u b = 1 := by
  unfold flag SparseWitness.hit
  split <;> simp

lemma cap {u : V → ℝ} {b : B} (hb : flag u b = 1) :
    ∑ i ∈ tile b, u i ≤ 131 := by
  by_contra he
  simp [flag,SparseWitness.hit,he] at hb

def gross (u : V → ℝ) := ∑ b, q b * flag u b


lemma raw (u : V → ℝ) (hw : ∀ i, u i ≤ w i) :
    gross u ≤ bill w u := by
  have ha := @cap u 0
  have hb := @cap u 1
  have hc := @cap u 2
  have hd := @cap u 3
  have he := @cap u 4
  have hf := @cap u 5
  have hg := @cap u 6
  have hj := @cap u 7
  norm_num [tile,sum_insert] at ha hb hc hd he hf hg hj
  norm_num [w,V,Fin.forall_fin_succ] at hw
  have hh := bound _ _ _ _ _ _ _ _ (bill w u)
    (bit u 0) (bit u 1) (bit u 2) (bit u 3) (bit u 4) (bit u 5) (bit u 6) (bit u 7)
  suffices hs : 48*flag u 0 + 38*flag u 1 + 10*flag u 2 + 10*flag u 3 + 42*flag u 4 +
      8*flag u 5 + 8*flag u 6 + 8*flag u 7 ≤ bill w u by
    simpa [gross,q,B,Fin.sum_univ_succ,add_assoc] using hs
  apply hh
  all_goals norm_num [bill,total,w,V,Fin.sum_univ_succ]
  · linarith
  · intro h₁; linarith [ha h₁]
  · intro h₁; linarith [hb h₁]
  · intro h₁; linarith [he h₁]
  · intro h₁ h₂ h₃; linarith [ha h₁,hb h₂,he h₃]
  · intro h₁ h₂ h₃ h₄; linarith [ha h₁,hc h₂,hd h₃,he h₄]
  · intro h₁ h₂; linarith [ha h₁,hj h₂]
  · intro h₁; linarith [hc h₁]
  · intro h₁; linarith [hd h₁]
  · intro h₁ h₂; linarith [hc h₁,hg h₂]
  · intro h₁ h₂; linarith [hd h₁,hf h₂]
  · intro h₁; linarith [hf h₁]
  · intro h₁; linarith [hg h₁]
  · intro h₁; linarith [hj h₁]
  intro h₁ h₂ h₃
  linarith [hf h₁,hg h₂,hj h₃]


lemma gross_gap (u : V → ℝ) : gross u = 0 ∨ 8 ≤ gross u := by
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

def extra (u : V → ℝ) := ∑ j, 1/100 * SparseWitness.hit u 131 (mark j)

lemma extra_le (u : V → ℝ) : extra u ≤ 1/25 := by
  refine le_trans (b:=(∑ _ : J, (1:ℝ)/100)) (sum_le_sum fun j _ => ?_) ?_
  · unfold SparseWitness.hit
    split <;> norm_num
  norm_num [J]

lemma extra_gap (u : V → ℝ) (hw : ∀ i, u i ≤ w i) :
    extra u = 0 ∨ 1 ≤ bill w u := by
  by_cases h : ∀ j, SparseWitness.hit u 131 (mark j) = 0
  · left; simp [extra,h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have ht : ∑ i ∈ mark j, u i ≤ 131 := by
    by_contra he
    simp [SparseWitness.hit,he] at hj
  right
  have hd := sum_le_sum_of_subset_of_nonneg (f:=fun i => w i-u i)
    (subset_univ (mark j)) fun i _ _ => sub_nonneg.mpr (hw i)
  rw [sum_sub_distrib,sum_sub_distrib,sizes] at hd
  unfold bill
  linarith only [hd,ht]

theorem all_signed (u : V → ℝ) (hw : ∀ i, u i ≤ w i) :
    (∑ a, x a * SparseWitness.hit u 131 (S a)) ≤ bill w u := by
  have hs : (∑ a, x a * SparseWitness.hit u 131 (S a)) = extra u + 199/200 * gross u := by
    simp only [x,S,A,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      extra,gross,flag,mul_sum,mul_assoc]
  rw [hs]
  have hc := raw u hw
  have he := extra_le u
  rcases gross_gap u with h0|ht
  · rcases extra_gap u hw with hz|hb <;> linarith
  linarith

theorem pass (F : Finset V) : SparsePackingTest.Pass S w 131 x F :=
  fun r hr _ => all_signed r hr

end TopKVoting.SparseMaskSigned
