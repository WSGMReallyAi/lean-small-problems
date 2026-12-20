module

public import LeanSmallProblems.FairAffineFamily

/-! All failures remaining after one serial construction have a
common, designated sole witness on some residual bundle. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {t k d : ℕ}

/-- The observer is indispensable on this exact remainder. -/
def sole (u : I → Set G → R) (X : I → Set G) (O : Set I) (a : I) (A : Set G) :=
  a ∈ O ∧ u a (X a) < u a A ∧ ∀ i ∈ O, i ≠ a → u i A ≤ u i (X i)

def narrow (k t : ℕ) (u : I → Set G → R) (a : I) (X : I → Set G) (j : I) (O : Set I) :=
  ∃ A ⊆ X j, A.ncard + k = (X j).ncard ∧ t < A.ncard ∧ t ≤ (X a).ncard ∧
    a ≠ j ∧ sole u X O a A ∧ ∀ B : Set G, B.ncard ≤ t → u a B ≤ u a (X a)

theorem width_pivot {h : ℕ} (width : h < Nat.card I) (m : ∀ i, StrictMono (u i))
    (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (ht : 0 < t)
    (cost : (Nat.card I - 2) * (d + 1) + t ≤ k + 1 ∨
      (2 ≤ t ∧ 1 ≤ d ∧ (Nat.card I - 2) * (d + 1) + t + 1 ≤ k + h)) (a : I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧
      ∀ X, Feasible X → live X = univ → ∀ j (O : Set I), h ≤ (O \ {j}).ncard → ¬ Pass u X j O k →
      (∃ i ∈ O, u i (X i) < u i (Y i)) ∨ narrow k t u a X j O := by
  classical
  let := Fintype.ofFinite I
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨b,ne⟩ := exists_ne a
  obtain ⟨H,_,s,best,strict⟩ := choose_best m a univ (t := t) (by rw [ncard_univ]; omega)
  obtain ⟨Z,V,z,l,za,zb,_,e,strong,safe,last⟩ := reserve_first m ne.symm
    (L := d + 1) (by omega) ht s (by omega)
  obtain ⟨Y,y,po,w,v⟩ := extend_face m z (by rw [l]; exact univ_nonempty)
  refine ⟨Y,y,po,w.trans l,fun X x c j O count bad ↦ ?_⟩
  by_cases g : ∃ i ∈ O, u i (X i) < u i (Y i)
  · exact .inl g
  right
  push Not at g
  have val := capacity x (i := j) (by rw [c]; trivial)
  rw [c,ncard_univ] at val
  have big : k < (X j).ncard := by
    by_contra! h
    exact bad ⟨_,Subset.rfl,h,fun i _ ↦ (m i).monotone (by simp)⟩
  have key (A : Set G) (aj : A ⊆ X j) (r : A.ncard = (X j).ncard - k)
      (p : ∀ i ∈ O, i ≠ a → u i A ≤ u i (X i)) : narrow k t u a X j O := by
    have gain : a ∈ O ∧ u a (X a) < u a A := by
      by_contra! q
      apply bad
      refine ⟨X j \ A,sdiff_subset,by rw [ncard_sdiff aj,r]; omega,fun i o ↦ ?_⟩
      apply ((m i).monotone (show X j \ (X j \ A) ⊆ A by grind)).trans
      by_cases ia : i = a
      · subst i; exact q o
      exact p i o ia
    have up := (v a).trans (g a gain.1)
    rw [za] at up
    refine ⟨A,aj,by omega,lt_of_not_ge fun h ↦ gain.2.not_ge
      ((best A (subset_univ _) h).trans up),
      le_of_not_gt fun h ↦ (strict _ (subset_univ _) h).not_ge up,?_,⟨gain.1,gain.2,p⟩,
      fun B h ↦ (best B (subset_univ _) h).trans up⟩
    intro h
    subst j
    exact gain.2.not_ge ((m a).monotone aj)
  by_cases room : (X j).ncard - k ≤ (X j ∩ V).ncard
  · obtain ⟨A,p,r⟩ := exists_subset_card_eq room
    apply key A (p.trans inter_subset_left) r
    intro i o ia
    exact (safe i ia A (p.trans inter_subset_right) (by omega)).trans ((v i).trans (g i o))
  have cheap : (Nat.card I - 2) * (d + 1) + t ≤ k + 1 := by
    rcases cost with cheap | ⟨two,pos,cap⟩
    · exact cheap
    have bound (i) (p : i ∈ O) (f : X i ⊆ V) :
        (if i = a then t else d + 1) ≤ (X i).ncard := by
      have up := (v i).trans (g i p)
      split
      · subst i
        rw [za] at up
        exact le_of_not_gt fun h ↦ (strict _ (subset_univ _) h).not_ge up
      · rename_i ni
        exact le_of_not_gt fun h ↦ (strong i ni _ f h).not_ge up
    have one : {i ∈ O \ {j} | X i ⊆ V}.ncard ≤ 1 := by
      apply ncard_le_one_iff_subsingleton.mpr
      intro i p u' f
      by_contra diff
      have lo := triple_size x c (q := k + d) (by omega) (show i ≠ j from p.1.2)
        diff (show j ≠ u' from Ne.symm f.1.2)
      have y1 := bound i p.1.1 p.2
      have y2 := bound u' f.1.1 f.2
      split_ifs at y1 y2 <;> first | omega | grind
    exact False.elim (room (stock_room x j (O \ {j}) (by simp) one (by omega)))
  have all : Vᶜ ⊆ X j := by
    have f := ncard_inter_add_ncard_sdiff_eq_ncard (X j) V
    have eq := eq_of_subset_of_ncard_le (show X j \ V ⊆ Vᶜ from fun _ r ↦ r.2)
      (by rw [ncard_compl]; omega)
    exact eq ▸ (show X j \ V ⊆ X j from sdiff_subset)
  obtain ⟨D,sub,_,card,o⟩ := last n
  obtain ⟨A,p,r⟩ := exists_subset_card_eq (s := D) (show (X j).ncard - k ≤ D.ncard by omega)
  have aj := p.trans (sub.trans all)
  apply key A aj r
  intro i oi ia
  have up := (v i).trans (g i oi)
  by_cases ib : i = b
  · subst i
    by_cases bj : b = j
    · subst j; exact (m b).monotone aj
    have pair := pair_size x c (q := k + d) (by omega) bj
    rw [zb] at up
    have inside : X b ⊆ V := fun g r ↦ by_contradiction fun out ↦ bj (x r (all out))
    exact False.elim ((m b ⟨inside,fun f ↦ by have := ncard_le_ncard f; omega⟩).not_ge up)
  exact ((m i).monotone p).trans ((o i ia ib).trans up)

theorem isolate (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (ht : 0 < t)
    (cost : (Nat.card I - 2) * (d + 1) + t ≤ k + 1) (a : I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧
      ∀ X, Feasible X → live X = univ → ∀ j O, ¬ Pass u X j O k →
      (∃ i ∈ O, u i (X i) < u i (Y i)) ∨ narrow k t u a X j O := by
  obtain ⟨Y,y,p,l,b⟩ := width_pivot (by omega : 0 < Nat.card I) m n size ht (.inl cost) a
  exact ⟨Y,y,p,l,fun X x c j O ↦ b X x c j O (Nat.zero_le _)⟩

/-- A profile with a missing indispensable observer admits a common
improvement, with no restriction on the size of the index type. -/
theorem omit_pivot {T : Type*} (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (ht : 0 < t)
    (cost : (Nat.card I - 2) * (d + 1) + t ≤ k + 1) (a : I)
    {X : T → I → Set G} {j : T → I} {O : T → Set I}
    (x : ∀ e, Feasible (X e)) (l : ∀ e, live (X e) = univ)
    (bad : ∀ e, ¬ Pass u (X e) (j e) (O e) k)
    (skip : ∀ e, ¬ narrow k t u a (X e) (j e) (O e)) :
    raised univ O u (fun e i ↦ u i (X e i)) := by
  obtain ⟨Y,y,p,v,z⟩ := isolate m n size ht cost a
  exact ⟨Y,y,p,v,fun e ↦ (z _ (x e) (l e) _ _ (bad e)).resolve_right (skip e)⟩

theorem critical (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d)
    (edge : Nat.card I = 2 + k / (d + 1)) (a : I) :
    let b := k % (d + 1) + 1
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧
      ∀ X, Feasible X → live X = univ → ∀ j O, ¬ Pass u X j O k →
      (∃ i ∈ O, u i (X i) < u i (Y i)) ∨
      (narrow k b u a X j O ∧ k + b < (X j).ncard ∧
        (X j).ncard + b ≤ k + d + 2) := by
  dsimp only
  have e := Nat.mod_add_div k (d + 1)
  rw [Nat.mul_comm (d + 1)] at e
  obtain ⟨Y,y,p,v,z⟩ := isolate m n size (by omega : 0 < k % (d + 1) + 1)
    (by rw [show Nat.card I - 2 = k / (d + 1) by omega]; omega) a
  refine ⟨Y,y,p,v,fun X x l j O bad ↦ ?_⟩
  rcases z X x l j O bad with hit | r
  · exact .inl hit
  refine .inr ⟨r,?_⟩
  obtain ⟨A,_,c,large,old,ne,_⟩ := r
  have := pair_size x l (q := k + d) (by omega) ne
  omega

/-- It suffices to rule out the pivot on the outcome itself, for
full observation only. -/
theorem fair_pivot (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (ht : 0 < t)
    (cost : (Nat.card I - 2) * (d + 1) + t ≤ k + 1) (a : I)
    (skip : ∀ Y, Partitioned Y → Efficient u Y → live Y = univ →
      ∀ j, ¬ Pass u Y j univ k → ¬ narrow k t u a Y j univ) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y := by
  obtain ⟨Y,y,p,v,z⟩ := isolate m n size ht cost a
  refine ⟨Y,y,p,v,fun j ↦ ?_⟩
  have ok : Pass u Y j univ k := by
    by_contra bad
    obtain ⟨i,_,f⟩ := (z _ y.1 v j univ bad).resolve_right (skip Y y p v j bad)
    exact f.false
  obtain ⟨D,f,b,h⟩ := ok
  exact ⟨D,f,b,fun i ↦ h i trivial⟩

/-- Every designated agent has a PO point where that agent alone
witnesses each remaining failure on an exact remainder, in a
two-sided size interval. No restriction on the valuations. -/
theorem frontier_interval (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (hd : 0 < d)
    (ht : 2 ≤ t) (cost : (Nat.card I - 2) * d + t ≤ k) (a : I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧
      ∀ j, ¬ Pass u Y j univ k → narrow k t u a Y j univ ∧
        k + t < (Y j).ncard ∧ (Y j).ncard + t ≤ k + d + 2 := by
  obtain ⟨Y,y,p,v,z⟩ := width_pivot (by omega : Nat.card I - 1 < Nat.card I) m n size
    (by omega : 0 < t) (.inr ⟨ht,hd,by rw [Nat.mul_add,Nat.mul_one]; omega⟩) a
  refine ⟨Y,y,p,v,fun j bad ↦ ?_⟩
  have w := z Y y.1 v j univ
    (by rw [ncard_sdiff (subset_univ _),ncard_univ,ncard_singleton]) bad
  rcases w with ⟨i,_,h⟩ | f
  · exact False.elim h.false
  refine ⟨f,?_⟩
  obtain ⟨A,_,e,l,b,ne,_⟩ := f
  have := pair_size y.1 v (q := k + d) (by omega) ne
  omega

end FairMany.Atlas.Joint
