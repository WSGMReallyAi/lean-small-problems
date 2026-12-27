module

public import LeanSmallProblems.TopKVoting.SparsePairUnion

/-! # A failure at a common name needs at least five positive voter types -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseObstruction
open SparseGreedy SparseRegions SparseEdges SparseHigh SparseLeader SparseDescent SparsePairUnion

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

def voters (w : V → ℝ) := univ.filter fun i => 0 < w i

lemma meet (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hl : 2 * h ≤ ∑ i, w i)
    {a b : A} (ha : Heavy S w x h a) (hb : Heavy S w x h b) :
    ∃ i, 0 < w i ∧ i ∈ S a ∧ i ∈ S b := by
  classical
  have hs := (small hk hw hx hf hh hl ha hb).1
  have he : (∑ i ∈ S a ∪ S b, w i) + (∑ i ∈ S a ∩ S b, w i) =
      (∑ i ∈ S a, w i) + (∑ i ∈ S b, w i) := sum_union_inter
  by_contra! hn
  have hp : (∑ i ∈ S a ∩ S b, w i) ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    exact le_of_not_gt fun hp => hn i hp (mem_inter.mp hi).1 (mem_inter.mp hi).2
  linarith only [hs,he,hp,mass hk hx hf hh ha.1,mass hk hx hf hh hb.1]

lemma leader_at (hc : Covered S P w x h) {i : V} (hi : 0 < w i) :
    ∃ a, Heavy S w x h a ∧ i ∈ S a := by
  obtain ⟨a,ha,hd⟩ := hc i hi
  exact ⟨a,⟨ha.1,hd⟩,ha.2.1⟩

open scoped Classical in
theorem outside_three (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hl : 2 * h ≤ ∑ i, w i)
    (hc : Covered S P w x h) {a : A} (ha : Heavy S w x h a) :
    #(S a ∩ voters w) + 3 ≤ #(voters w) := by
  classical
  obtain ⟨i,hi,h₁,_⟩ := miss hk hw hx hf hh hl ha ha ha
  obtain ⟨b,hb,hib⟩ := leader_at hc hi
  obtain ⟨j,hj,h₂,hjb,_⟩ := miss hk hw hx hf hh hl ha hb hb
  obtain ⟨c,hd,hjc⟩ := leader_at hc hj
  obtain ⟨l,hl',h₃,hlb,hlc⟩ := miss hk hw hx hf hh hl ha hb hd
  have hji : j ≠ i := by rintro rfl; exact hjb hib
  have hli : l ≠ i := by rintro rfl; exact hlb hib
  have hlj : l ≠ j := by rintro rfl; exact hlc hjc
  have he : insert l (insert j (insert i (S a ∩ voters w))) ⊆ voters w :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,hl'⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,hj⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _,hi⟩) inter_subset_right))
  have hs := card_le_card he
  rw [card_insert_of_notMem (by simp [hlj,hli,h₃]),
    card_insert_of_notMem (by simp [hji,h₂]),card_insert_of_notMem (by simp [h₁])] at hs
  exact hs

theorem count (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hl : 2 * h ≤ ∑ i, w i)
    (hc : Covered S P w x h) : 5 ≤ #(voters w) := by
  classical
  have hn : ∃ i, 0 < w i := by
    by_contra! he
    have hs := sum_nonpos (s:=univ) fun i _ => he i
    linarith
  obtain ⟨i,hi⟩ := hn
  obtain ⟨a,ha,_⟩ := leader_at hc hi
  obtain ⟨j,hj,hja,_⟩ := miss hk hw hx hf hh hl ha ha ha
  obtain ⟨b,hb,hjb⟩ := leader_at hc hj
  obtain ⟨l,hl',hla,hlb⟩ := meet hk hw hx hf hh hl ha hb
  have he : 1 < #(S b ∩ voters w) := one_lt_card.mpr
    ⟨j,mem_inter.mpr ⟨hjb,mem_filter.mpr ⟨mem_univ _,hj⟩⟩,
      l,mem_inter.mpr ⟨hlb,mem_filter.mpr ⟨mem_univ _,hl'⟩⟩,by rintro rfl; exact hja hla⟩
  exact le_trans (Nat.add_le_add_right he 3) (outside_three hk hw hx hf hh hl hc hb)

theorem few (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hl : 2 * h ≤ ∑ i, w i)
    (hc : #(voters w) ≤ 4) :
    2 * edges S x ≤ penalty h (∑ i, w i) := by
  by_contra! he
  obtain ⟨v,y,hv,hy,hf',hl',_,hu⟩ := reduce hk hw hx hf hh hl he
  have hn := count hk (fun i => (hv i).1) (fun a => (hy a).1) hf' hh hl'.le hu
  have hsub : voters v ⊆ voters w := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (hv i).2⟩
  exact Nat.not_succ_le_self 4 (hn.trans ((card_le_card hsub).trans hc))

end TopKVoting.SparseObstruction
