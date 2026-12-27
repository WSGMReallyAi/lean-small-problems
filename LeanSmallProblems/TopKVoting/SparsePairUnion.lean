module

public import LeanSmallProblems.TopKVoting.SparseDescent

/-! # The same pair obstruction above and below the triple threshold -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePairUnion
open SparseGreedy SparseRegions SparseEdges SparseHigh SparseDescent

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

open scoped Classical in
def avoid (S : A → Finset V) (x : A → ℝ) (U : Finset V) :=
  ∑ c, if Disjoint (S c) U then x c else 0

theorem complement (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h)
    {U : Finset V} (hu : 0 < avoid S x U) :
    (∑ i ∈ U, w i) + h + avoid S x U ≤ ∑ i, w i := by
  classical
  let y (b : A) := if Disjoint (S b) U then x b else 0
  let v (i : V) := if i ∈ U then 0 else w i
  have hv (i : V) : 0 ≤ v i := by unfold v; split <;> first | exact hw i | exact le_rfl
  have hy (b : A) : 0 ≤ y b ∧ y b ≤ x b := by unfold y; split <;> simp [hx b]
  have hn : ∃ b, 0 < y b := by
    by_contra! he
    exact hu.not_ge (sum_nonpos fun b _ => he b)
  have hyf : Fits S P v h y := by
    intro b hb
    have hd' : Disjoint (S b) U := by
      by_contra he
      simp [y,he] at hb
    refine (add_le_add le_rfl (sum_le_sum fun j _ => (hy j).2)).trans
      ((hf b (hb.trans_le (hy b).2)).trans_eq ?_)
    exact sum_congr rfl fun i hi => (ite_eq_right (disjoint_left.mp hd' hi)).symm
  have hq := arbitrary_region hk hv (fun b => (hy b).1) hyf hh hn
  have he : (∑ i ∈ U, w i) + ∑ i, v i = ∑ i, w i := by
    rw [← show (∑ i, if i ∈ U then w i else 0) = ∑ i ∈ U, w i by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter],← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold v; split <;> simp
  change _ + _ + (∑ b, y b) ≤ _
  linarith only [he,hq]

open scoped Classical in
theorem inclusion (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hw' : 2 * h ≤ ∑ i, w i)
    (U T : Finset V) (hu : h ≤ ∑ i ∈ U, w i) (ht : h ≤ ∑ i ∈ T, w i) :
    2 * h + avoid S x U + avoid S x T ≤ (∑ i, w i) + avoid S x (U ∪ T) := by
  classical
  let y (c : A) := if Disjoint (S c) U ∨ Disjoint (S c) T then x c else 0
  have hy (c : A) : 0 ≤ y c ∧ y c ≤ x c := by unfold y; split <;> simp [hx c]
  have hyf : Fits S P w h y := fun c hc =>
    (add_le_add le_rfl (sum_le_sum fun j _ => (hy j).2)).trans (hf c (hc.trans_le (hy c).2))
  have he (c : A) (hc : 0 < y c) : Disjoint (S c) U ∨ Disjoint (S c) T := by
    by_contra! hn
    simp [y,hn.1,hn.2] at hc
  have hn := SparseDouble.union_bound hk hw (fun c => (hy c).1) hyf hh hw' _ _ hu ht he
  have hs : (∑ c, y c) + avoid S x (U ∪ T) = avoid S x U + avoid S x T := by
    unfold avoid
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases h₁ : Disjoint (S c) U <;> by_cases h₂ : Disjoint (S c) T <;>
      simp [y,h₁,h₂]
  linarith only [hn,hs]

def Heavy (S : A → Finset V) (w : V → ℝ) (x : A → ℝ) (h : ℝ) (a : A) :=
  0 < x a ∧ slope h (∑ i, w i) < 2 * away S x a

open scoped Classical in
theorem small (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hw' : 2 * h ≤ ∑ i, w i)
    {a b : A} (ha : Heavy S w x h a) (hb : Heavy S w x h b) :
    (∑ i ∈ S a ∪ S b, w i) < 2*h ∧
      (∑ i ∈ S a ∪ S b, w i) + h < ∑ i, w i := by
  have hi := inclusion hk hw hx hf hh hw' _ _
    (mass hk hx hf hh ha.1).le (mass hk hx hf hh hb.1).le
  change 2*h + away S x a + away S x b ≤ _ at hi
  have hp : max ((∑ i, w i) - 3*h) 0 < avoid S x (S a ∪ S b) := by
    have h₁ := ha.2
    have h₂ := hb.2
    unfold SparseDescent.slope at h₁ h₂
    linarith only [hi,h₁,h₂]
  have h₃ := lt_of_le_of_lt (le_max_right _ _) hp
  have h₄ := lt_of_le_of_lt (le_max_left _ _) hp
  have hc := complement hk hw hx hf hh h₃
  constructor <;> linarith only [hc,h₃,h₄]

theorem miss (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hw' : 2 * h ≤ ∑ i, w i)
    {a b c : A} (ha : Heavy S w x h a) (hb : Heavy S w x h b) (hc : Heavy S w x h c) :
    ∃ i, 0 < w i ∧ i ∉ S a ∧ i ∉ S b ∧ i ∉ S c := by
  classical
  let T (u v : A) := (S u ∪ S v)ᶜ
  have he (u v : A) (hu : Heavy S w x h u) (hv : Heavy S w x h v) :
      h < (∑ i ∈ T u v, w i) ∧ (∑ i, w i) - 2*h < ∑ i ∈ T u v, w i := by
    obtain ⟨h₁,h₂⟩ := small hk hw hx hf hh hw' hu hv
    have hs := sum_add_sum_compl (S u ∪ S v) w
    unfold T
    constructor <;> linarith only [hs,h₁,h₂]
  by_contra! hn
  have hcov (i) (hi : 0 < w i) : i ∈ S a ∨ i ∈ S b ∨ i ∈ S c := by
    by_contra! he
    exact he.2.2 (hn i hi he.1 he.2.1)
  have hd (u v : A) : Disjoint (T u v) (S u) ∧ Disjoint (T u v) (S v) := by
    have h0 : Disjoint (T u v) (S u ∪ S v) := disjoint_compl_left
    exact disjoint_union_right.mp h0
  have hs := outside_weight hw (hd b c).1 (hd b c).2 (hd a c).1 (hd a c).2
    (hd a b).1 (hd a b).2 hcov
  obtain ⟨h₁,h₂⟩ := he b c hb hc
  obtain ⟨h₃,h₄⟩ := he a c ha hc
  obtain ⟨h₅,h₆⟩ := he a b ha hb
  linarith only [hs,h₁,h₄,h₅]

end TopKVoting.SparsePairUnion
