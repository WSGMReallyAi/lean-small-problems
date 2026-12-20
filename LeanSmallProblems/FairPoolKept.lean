module

public import LeanSmallProblems.FairPoolForce

/-! Exact minimum deletion cost with all private goods kept at home. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] {E : I × Bool → Set G} {l b : ℕ}

lemma Supply.needs_both (s : Supply D C) (p : Partitioned X)
    (po : Efficient (exchangeable D C) X) (fair : EF k (exchangeable D C) X)
    (m : Kept D C E X) : Together E := by
  intro g
  have need (i j : Bool) (h : (E (g,i)).Nonempty) : (E (g,j)).Nonempty := by
    rw [← m.2] at h ⊢
    have sub : X (g,i) ⊆ X (g, true) ∪ X (g, false) := by
      cases i
      · exact subset_union_right
      exact subset_union_left
    have eq := force_three s p.1 po fair (m.1 g) (h.mono (inter_subset_inter sub Subset.rfl)) j
    exact ((D g).view_token (s.mark g)).mp ((D g).level_three eq (mem_insert _ _))
  exact ⟨need true false,need false true⟩

lemma rank_size (P : PairBlock G k) {A B : Set G} (i : Bool)
    (d : Disjoint A B) (r : P.rank C (!i) B = 3) (f : P.pooled C (!i) A ≤ P.pooled C (!i) B) :
    P.localSize A ≤ 2 * k + 1 := by
  have w := P.from_view (P.sub (!i)) (insert_subset_iff.mp (P.level_three r)).2
  have h : A ∩ P.M ⊆ A ∩ P.T (!i) :=
    fun _ a ↦ ⟨a.1,a.2,fun t ↦ disjoint_left.mp d a.1 (w t)⟩
  by_contra! big
  have hi : 4 ≤ P.rank C (!i) A := by
    apply P.high
    rw [P.view_count]
    exact (show 2 * k + 2 ≤ P.localSize A by omega).trans (ncard_le_ncard h)
  have := P.rank_le f
  omega

lemma Supply.has_gap (s : Supply D C) (p : Feasible X) (po : Efficient (exchangeable D C) X)
    (fair : ∀ i j, exchangeable D C i (X j) ≤ exchangeable D C i (X i))
    {g : I} (pos : ((X (g, true) ∪ X (g, false)) ∩ C).Nonempty) :
    ¬ (D g).M ⊆ X (g, true) ∪ X (g, false) := by
  intro sub
  have ef : EF k (exchangeable D C) X := fun i j ↦
    ⟨∅,empty_subset _,by simp,by simpa using fair i j⟩
  have n := force_three s p po ef sub pos
  have dis := pair_dis p g
  have a := rank_size (D g) true dis (n false) (fair (g, false) (g, true))
  have c := rank_size (D g) false dis.symm (n true) (fair (g, true) (g, false))
  have h := ncard_le_ncard (show (D g).M ⊆
      X (g, true) ∩ (D g).M ∪ X (g, false) ∩ (D g).M from
    fun _ x ↦ (sub x).elim (fun t ↦ .inl ⟨t,x⟩) (fun t ↦ .inr ⟨t,x⟩))
  rw [ncard_union_eq (dis.mono inter_subset_left inter_subset_left),(D g).size] at h
  unfold localSize at a c
  omega

lemma Supply.positive [Nonempty I] (s : Supply D C) (p : Partitioned X)
    (po : Efficient (exchangeable D C) X) (f : EF l (exchangeable D C) X)
    (keep : ∀ g, (D g).M ⊆ X (g, true) ∪ X (g, false)) : 0 < l := by
  by_contra! n
  have fair (i j) : exchangeable D C i (X j) ≤ exchangeable D C i (X i) := by
    obtain ⟨R,_,m,w⟩ := f i j
    have empty := (ncard_eq_zero (toFinite R)).mp (by omega)
    simpa [empty] using w
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨⟨g,i⟩,t⟩ := p.2 (D a).z
  apply s.has_gap p.1 po fair (g := g) _ (keep g)
  exact ⟨_,by cases i <;> simp [t],s.mark a⟩

omit [Finite G] in
lemma common_observers {J V : Type*} [LinearOrder V] {u : J → Set G → V} {Z : J → Set G}
    {t : ℕ} (f : UniformEF t u Z) (le : t ≤ l) : Observers b l Z (contours u Z) := by
  intro j _ _
  obtain ⟨R,h,n,pay⟩ := f j
  exact ⟨R,h,n.trans le,fun i _ ↦ pay i⟩

theorem Supply.kept_iff [Finite I] [Nonempty I] (s : Supply D C) (e : Shares C E)
    (hk : 0 < k) (hl : l ≤ k) (hb : 0 < b) :
    (∃ X, Partitioned X ∧ Efficient (exchangeable D C) X ∧ Kept D C E X ∧
      Observers b l X (contours (exchangeable D C) X)) ↔ Together E ∧ 0 < l := by
  constructor
  · rintro ⟨X,p,po,m,o⟩
    have f := Observers.ef hb o
    refine ⟨s.needs_both p po ?_ m,s.positive p po f m.1⟩
    intro i j
    obtain ⟨R,h,n,w⟩ := f i j
    exact ⟨R,h,n.trans hl,w⟩
  rintro ⟨both,pl⟩
  obtain ⟨X,p,po,m,f⟩ := s.realize e both hk
  exact ⟨X,p,po,m,common_observers f pl⟩

end FairMany.PairBlock
