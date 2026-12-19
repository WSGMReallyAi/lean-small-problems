module

public import LeanSmallProblems.FairWeight

/-! A designated agent can take their best small subset of their bundle
and the free stock, while all roots still improve strictly. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {k d r s : ℕ} {j : I}

/-- Protect a designated observer against all small subsets of the
available pool. Reuse any relinquished old goods in the other boosts. -/
theorem reserve_one (hz : Good u Z) (hu : ∀ i, StrictMono (u i)) (q : I)
    (small : (Z q).ncard < r) (pos : 0 < (Free Z).ncard)
    (budget : (Big Z \ {q}).ncard + r ≤ (Free Z).ncard + (Z q).ncard) :
    ∃ X, Feasible X ∧ (∀ i, u i (Z i) ≤ u i (X i)) ∧
      (∀ i ∈ Big Z, u i (Z i) < u i (X i)) ∧
      (∀ A ⊆ Free Z ∪ Z q, A.ncard ≤ r → u q A ≤ u q (X q)) ∧
      ∀ l ∈ Big Z, l ≠ q → ∃ x ∈ Free Z ∪ Z q, x ∉ Z l ∧ X l = insert x (Z l) := by
  classical
  let P := Free Z ∪ Z q
  obtain ⟨x,xf⟩ := (ncard_pos (by toFinite_tac)).mp pos
  have inc : insert x (Z q) ⊆ P := insert_subset (.inl xf) subset_union_right
  have card := ncard_insert_le x (Z q)
  obtain ⟨A,⟨sub,sz⟩,mx⟩ := Set.Finite.exists_maximalFor (u q)
    {A | A ⊆ P ∧ A.ncard ≤ r} (by toFinite_tac) ⟨_,inc,by omega⟩
  have best (B) (b : B ⊆ P) (c : B.ncard ≤ r) : u q B ≤ u q A :=
    le_of_not_gt fun g ↦ g.not_ge (mx ⟨b,c⟩ g.le)
  have gain := (hu q (ssubset_insert (xf q))).trans_le (best _ inc (by omega))
  let W l := if l = q then A else Z l
  have eq : W q = A := by simp [W]
  have rest (l) (h : l ≠ q) : W l = Z l := ite_eq_right h
  have only (y) (a : y ∈ P) (l) (b : y ∈ Z l) : l = q :=
    a.elim (fun f ↦ False.elim (f l b)) (fun z ↦ hz.alloc b z)
  have feas : Feasible W := by
    intro i l y a b
    by_cases e : i = q <;> by_cases f : l = q
    · exact e.trans f.symm
    · rw [e,eq] at a
      exact e.trans (only y (sub a) l (rest l f ▸ b)).symm
    · rw [f,eq] at b
      exact (only y (sub b) i (rest i e ▸ a)).trans f.symm
    exact hz.alloc (rest i e ▸ a) (rest l f ▸ b)
  have spare : P \ A ⊆ Free W := by
    rintro y ⟨p,a⟩ l b
    by_cases e : l = q
    · exact a (by rwa [e,eq] at b)
    exact e (only y p l (rest l e ▸ b))
  have num := ncard_sdiff_add_ncard_of_subset sub
  have total : P.ncard = (Free Z).ncard + (Z q).ncard :=
    ncard_union_eq (disjoint_left.mpr fun _ f z ↦ f q z)
  obtain ⟨X,hx,v,g,_,added⟩ := boost feas hu (Big Z \ {q})
    (le_trans (by omega) (ncard_le_ncard spare))
  refine ⟨X,hx,?_,?_,fun B b c ↦ (best B b c).trans (by rw [← eq]; exact v _),?_⟩
  · intro i
    by_cases e : i = q
    · rw [e]; exact gain.le.trans (by rw [← eq]; exact v _)
    rw [← rest i e]; exact v _
  · intro i a
    by_cases e : i = q
    · rw [e]; exact gain.trans_le (by rw [← eq]; exact v _)
    rw [← rest i e]; exact g _ ⟨a,e⟩
  intro l bl ne
  obtain ⟨y,f,yx⟩ := added l ⟨bl,ne⟩
  refine ⟨y,?_,fun a ↦ f l (by rwa [rest l ne]),by rwa [rest l ne] at yx⟩
  by_cases b : y ∈ Z q
  · exact .inr b
  exact .inl (fun i a ↦ by
    by_cases c : i = q
    · exact b (c ▸ a)
    exact f i (by rwa [rest i c]))

omit [Finite I] in
theorem LocalBest.free_safe (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (opt : LocalBest u Z r) (low : ∀ x ∈ Free Z, ∀ l, u l {x} < u l (Z l))
    {A : Set G} (sub : A ⊆ Free Z) (small : A.ncard ≤ r) :
    Safe u Z A := by
  by_contra bad
  obtain ⟨C,c,pc,i,g⟩ := desired_piece hu (fun x e ↦ low _ (sub e)) bad
  obtain ⟨X,w,v,eq,off⟩ := replace hz i C (c.trans sub) pc.1
    (fun e ↦ (pc.2 e).1) g.le (fun e ↦ (pc.2 e).2)
  apply g.not_ge
  rw [← eq]
  refine opt X w ?_ v i
  intro l
  by_cases e : l = i
  · left; rw [e,eq]; exact (ncard_le_ncard c).trans small
  exact .inr ⟨l,off l e⟩


/-- In particular, a failed bundle cannot have residual size two at
any strictly boosted two-item optimum, regardless of the number of roots. -/
theorem Limited.residue (hz : Limited u Z 2)
    (hu : ∀ l, StrictMono (u l)) (hy : Partitioned Y)
    (ac : Accessible u Z) (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (m : Nat.card G = Nat.card I + k + d) (dk : d ≤ k)
    (bad : Fails u Y k (Y j)) :
    ∃ s, (Y j).ncard = k + s ∧ 3 ≤ s ∧
      s + (Big Z).ncard + (Y j ∩ Rigid Z ∅).ncard ≤ d + 2 ∧
      k + 2*s ≤ d + 3 + (Y j ∩ Free Z).ncard := by
  have est := estimate (T := ∅) (D := ∅) (by simp) Subset.rfl hu hz.toGood hy.1 v (by simp)
    (fun x a i ↦ (low x a i).le) (fun x a i _ ↦ low x a i) m j
  have big : k < (Y j).ncard := by
    by_contra! z
    exact bad ⟨Y j,Subset.rfl,z,fun l ↦ (hu l).monotone (by simp)⟩
  have two : k + 2 ≤ (Y j).ncard := by
    by_contra! z
    obtain ⟨x,y,h⟩ := not_subset.mp (show ¬ Y j ⊆ Rigid Z ∅ by
      intro a; rw [inter_eq_self_of_subset_left a] at est
      have ne : (Big Z).Nonempty := by
        by_contra e
        exact (show j ∉ (∅ : Set I) by simp)
          (ac ∅ (not_nonempty_iff_eq_empty.mp e).subset (by simp [SinglesClosed]) j)
      have := (ncard_pos (by toFinite_tac)).mpr ne
      omega)
    refine bad ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem y]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by grind]
    exact fun l ↦ (low x h l).le.trans (v l)
  let s := (Y j).ncard - k
  have eq : (Y j).ncard = k + s := by unfold s; omega
  obtain ⟨c,more⟩ := hz.free_inside hu hy ac low v up m bad eq
  refine ⟨s,eq,?_,by omega,c⟩
  by_contra! small
  have := more (by omega)
  obtain ⟨A,a,_,ca⟩ := exists_subset_ncard_eq (show 2 ≤ (Y j ∩ Free Z).ncard by omega)
  exact threat v bad eq (a.trans inter_subset_left) (by omega)
    (hz.localBest.free_safe hu hz.toGood (free_low low) (a.trans inter_subset_right) ca.le)

variable [Nonempty I]

/-- A counterexample would force a dense family of demands even after
protecting an arbitrary agent. All s-subsets of the indicated stock
must still be strictly desired by someone else. -/
theorem Limited.demands (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (hk : 0 < k) (hd : 0 < d) (dk : d ≤ k)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) (q : I) :
    ∃ s B, 3 ≤ s ∧ s + (Big Z).ncard + (B ∩ Rigid Z ∅).ncard ≤ d + 2 ∧
      B.ncard = k + s ∧ k + 2*s ≤ d + 3 + (B ∩ Free Z).ncard ∧
      ∀ A ⊆ B ∩ (Free Z ∪ Z q), A.ncard = s →
        ∃ i, i ≠ q ∧ u i (Z i) < u i A ∧
          (i ∈ Big Z → ∃ x ∉ Z i, u i (insert x (Z i)) < u i A) := by
  obtain ⟨few,ac,low⟩ := hz.few_roots hu m hk hd dk no
  have stock := hz.two_stock m
  let r := d + 2 - (Big Z).ncard
  have rr : r + (Big Z).ncard = d + 2 := by unfold r; omega
  have := hz.cap q
  have := (ncard_pos (by toFinite_tac)).mpr (hz.ne q)
  have := ncard_le_ncard (sdiff_subset (s := Big Z) (t := {q}))
  obtain ⟨X,hx,v,g,top,add⟩ := reserve_one (r := r) hz.toGood hu q (by omega) (by omega) (by omega)
  obtain ⟨Y,hy,full,po,w⟩ := extend hu hx
  have val (l) := (v l).trans (w l)
  have up (l) (a : l ∈ Big Z) := (g l a).trans_le (w l)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from
    fun z ↦ no ⟨Y,⟨hy,full⟩,po,z⟩)
  obtain ⟨s,sz,three,b,c⟩ := hz.residue hu ⟨hy,full⟩ ac low val up m dk bad
  refine ⟨s,Y j,three,b,sz,c,?_⟩
  intro A sub e
  have notSafe := threat w bad sz (sub.trans inter_subset_left) e.ge
  unfold Safe at notSafe
  push Not at notSafe
  obtain ⟨l,a⟩ := notSafe
  have ne : l ≠ q := by
    rintro rfl
    exact a.not_ge (top A (sub.trans inter_subset_right) (by omega))
  refine ⟨l,ne,(v l).trans_lt a,?_⟩
  intro bl
  obtain ⟨x,_,out,y⟩ := add l bl ne
  exact ⟨x,out,by rwa [← y]⟩

end FairMany.Growing
