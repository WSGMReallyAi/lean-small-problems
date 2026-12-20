module

public import LeanSmallProblems.FairFlowRealize

/-! Necessity for ordinary EF with any smaller deletion budget. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}
variable [Finite G] {l : ℕ}

lemma cheap_offer (P : PairBlock G k) (i : Bool) {A B : Set G} (hk : 0 < k)
    (hl : l ≤ k) (d : Disjoint A B) (a : A ⊆ P.M) (b : B ⊆ P.M)
    (order : B.ncard ≤ A.ncard) (s : A.ncard + B.ncard ≤ 4 * k + 1)
    (gap : A.ncard + B.ncard + l ≤ 4 * k + 3)
    (fair : ∃ E ⊆ A, E.ncard ≤ l ∧ P.score (!i) (A \ E) ≤ P.score (!i) B) :
    ∃ S, P.Improves i A B S ∧ S.ncard = k + 2 + max (k + 1) B.ncard := by
  obtain ⟨E,h,n,f⟩ := fair
  have sm := P.tiny hk (i := !i) b (by omega)
  have lo := P.fair_low i d ⟨E,h,n.trans hl,f⟩
  have below : P.level i A < 4 := by
    by_contra! high
    have c := (P.level_four (by omega : P.level i A = 4)).trans
      ((P.count_le_local i A).trans (P.local_le A))
    have := ncard_le_ncard_sdiff_add_ncard A E
    have w := P.own_wing (le_antisymm sm (P.envy_size b (sdiff_subset.trans a) f (by omega)))
    have q := P.other (!i) w d.symm
    rw [Bool.not_not] at q
    have := P.level_four (by omega : P.level i A = 4)
    omega
  have low := P.below_token i below (fun e ↦ P.outside (a (e (mem_insert _ _))))
  obtain ⟨C,w,t,m⟩ := exists_subsuperset_card_eq (n := max (k + 1) B.ncard) (P.wing i)
    (by rw [P.small]; omega) (by rw [P.t_size]; omega)
  let L := insert P.z (P.W i)
  have sep : Disjoint L C := by
    apply disjoint_left.mpr
    rintro _ (rfl|v) y
    · exact P.outside (t y).1
    exact (t y).2 v
  have gain := P.gain i (low.trans_le (P.token i (A := L) Subset.rfl))
  have pay : P.score (!i) B ≤ P.score (!i) C := by
    have high := P.base (!i) w
    rcases (sm.trans high).eq_or_lt with e|e
    · apply Prod.Lex.toLex_le_toLex.mpr
      refine .inr ⟨e,Prod.Lex.toLex_le_toLex.mpr ?_⟩
      rw [inter_eq_self_of_subset_left b,
        inter_eq_self_of_subset_left (show C ⊆ P.M from t.trans sdiff_subset)]
      exact (show B.ncard ≤ C.ncard by omega).eq_or_lt.elim (fun v ↦ .inr ⟨v,v.le⟩) .inl
    exact (P.gain (!i) e).le
  refine ⟨L ∪ C,⟨_,_,subset_union_left,subset_union_right,sep,gain.le,pay,.inl gain⟩,?_⟩
  rw [ncard_union_eq sep,m]
  unfold L
  rw [ncard_insert_of_notMem (fun h ↦ P.outside (P.sub i h)),P.small]

theorem Network.budget_necessary [Finite I] (u : Network D a U) (d : Family D) (hk : 0 < k)
    (hl : l ≤ k) (p : Partitioned X) (po : Efficient (market D) X)
    (f : EF l (market D) X) (m : Matches D a U X) : ValidAt D a U l := by
  by_cases zero : l = 0
  · subst l
    refine u.necessary d ⟨p,po,?_⟩ m hk
    intro i j
    obtain ⟨E,_,h,e⟩ := f i j
    have empty := ncard_eq_zero (toFinite E) |>.mp (Nat.eq_zero_of_le_zero h)
    simpa [empty] using e
  have w : Weak D X := ⟨p,po,fun i j ↦ by
    obtain ⟨E,h,n,t⟩ := f i j
    exact ⟨E,h,n.trans hl,t⟩⟩
  obtain ⟨h,s,pure,bound⟩ := u.basic d w m
  refine ⟨h,s,pure,bound,?_⟩
  intro g ne small
  by_cases e : 4 * k + 4 ≤ (U g).ncard + l
  · exact .inl e
  refine .inr ⟨fun t ↦ False.elim (zero t),?_⟩
  have sub := (pure g ne).resolve_right fun t ↦ by
    have := ncard_le_ncard t
    rw [(D g).size] at this
    omega
  have a' : X (g,true) ⊆ (D g).M := subset_union_left.trans ((m.2 g).subset.trans sub)
  have b' : X (g,false) ⊆ (D g).M := subset_union_right.trans ((m.2 g).subset.trans sub)
  have dis := pair_dis p.1 g
  have n := m.mass_eq p.1 g
  unfold mass at n
  rcases le_total (X (g,false)).ncard (X (g,true)).ncard with t|t
  · obtain ⟨S,o,c⟩ := cheap_offer (D g) true hk hl dis a' b' t (by omega) (by omega)
      (f (g,false) (g,true))
    have b := (d.limit w m.1 ne (offer (i := true) o)).1
    rw [m.mass_eq p.1,m.mass_eq p.1] at b
    omega
  obtain ⟨S,o,c⟩ := cheap_offer (D g) false hk hl dis.symm b' a' t (by omega) (by omega)
    (f (g,true) (g,false))
  have b := (d.limit w m.1 ne (offer (i := false) o)).1
  rw [m.mass_eq p.1,m.mass_eq p.1] at b
  omega

end FairMany.PairBlock
