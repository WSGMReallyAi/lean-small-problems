module

public import LeanSmallProblems.TopKVoting.SparseDouble

/-! # Simultaneously high avoidance requires common witnesses -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseHigh
open SparseGreedy SparseRegions SparseEdges SparseDouble

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

omit [Fintype A] [Fintype V] in
theorem mass (hk : History S P k) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) {a : A} (ha : 0 < x a) :
    h < ∑ i ∈ S a, w i := by
  refine lt_of_lt_of_le ?_ (hf a ha)
  exact lt_add_of_pos_right _ (ha.trans_le (single_le_sum (fun c _ => hx c)
    (self_of_fit hf hk hx hh ha)))

def High (S : A → Finset V) (w : V → ℝ) (x : A → ℝ) (h : ℝ) (a : A) :=
  0 < x a ∧ (∑ i, w i) - 2 * h < 2 * away S x a

theorem common (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hw' : 2 * h ≤ ∑ i, w i)
    {a b : A} (ha : High S w x h a) (hb : High S w x h b) :
    ∃ c, 0 < x c ∧ Disjoint (S c) (S a) ∧ Disjoint (S c) (S b) := by
  classical
  by_contra! nh
  let y (c : A) := (if Disjoint (S c) (S a) then x c else 0) +
    (if Disjoint (S c) (S b) then x c else 0)
  have hy (c : A) : 0 ≤ y c ∧ y c ≤ x c := by
    rcases (hx c).eq_or_lt with hz|hp
    · simp [y,← hz]
    by_cases hc : Disjoint (S c) (S a)
    · simp [y,hc,nh c hp hc,hp.le]
    simp only [y,ite_eq_right hc,zero_add]
    split <;> simp [hp.le]
  have hyf : Fits S P w h y := fun c hc =>
    (add_le_add le_rfl (sum_le_sum fun j _ => (hy j).2)).trans (hf c (hc.trans_le (hy c).2))
  have he (c : A) (hc : 0 < y c) : Disjoint (S c) (S a) ∨ Disjoint (S c) (S b) := by
    by_contra! ht
    simp [y,ht.1,ht.2] at hc
  have hn := union_bound hk hw (fun c => (hy c).1) hyf hh hw' _ _
    (mass hk hx hf hh ha.1).le (mass hk hx hf hh hb.1).le he
  have hy' : ∑ c, y c = away S x a + away S x b := sum_add_distrib
  linarith only [hn,hy',ha.2,hb.2]

lemma outside_weight (hw : ∀ i, 0 ≤ w i) {E F G X Y Z : Finset V}
    (he : Disjoint X F) (he' : Disjoint X G)
    (hf : Disjoint Y E) (hf' : Disjoint Y G)
    (hg : Disjoint Z E) (hg' : Disjoint Z F)
    (hxyz : ∀ i, 0 < w i → i ∈ E ∨ i ∈ F ∨ i ∈ G) :
    (∑ i ∈ X, w i) + (∑ i ∈ Y, w i) + (∑ i ∈ Z, w i) ≤ ∑ i, w i := by
  classical
  have hsum (U : Finset V) : ∑ i ∈ U, w i = ∑ i, if i ∈ U then w i else 0 := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsum X,hsum Y,hsum Z,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (hw i).eq_or_lt with hz|hi
  · simp [← hz]
  rcases hxyz i hi with ha|hb|hc
  · simp [disjoint_right.mp hf ha,disjoint_right.mp hg ha]
    split <;> simp [hi.le]
  · simp [disjoint_right.mp he hb,disjoint_right.mp hg' hb]
    split <;> simp [hi.le]
  simp [disjoint_right.mp he' hc,disjoint_right.mp hf' hc]
  split <;> simp [hi.le]

theorem triple (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hl : 2 * h ≤ ∑ i, w i) (hu : ∑ i, w i ≤ 3 * h)
    {a b c : A} (ha : High S w x h a) (hb : High S w x h b) (hc : High S w x h c) :
    ∃ i, 0 < w i ∧ i ∉ S a ∧ i ∉ S b ∧ i ∉ S c := by
  obtain ⟨a',ha',hab,hac⟩ := common hk hw hx hf hh hl hb hc
  obtain ⟨b',hb',hba,hbc⟩ := common hk hw hx hf hh hl ha hc
  obtain ⟨c',hc',hca,hcb⟩ := common hk hw hx hf hh hl ha hb
  by_contra! hn
  have hcov (i) (hi : 0 < w i) : i ∈ S a ∨ i ∈ S b ∨ i ∈ S c := by
    by_contra! he
    exact he.2.2 (hn i hi he.1 he.2.1)
  linarith only [outside_weight hw hab hac hba hbc hca hcb hcov,hu,
    mass hk hx hf hh ha',mass hk hx hf hh hb',mass hk hx hf hh hc']

end TopKVoting.SparseHigh
