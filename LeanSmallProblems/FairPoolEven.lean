module

public import LeanSmallProblems.FairPoolRoute

/-! The unrestricted zero-deletion boundary for an even common supply. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] [Finite I]

omit [Finite I] in
lemma combine_plan {U : I → Set G} (hk : 0 < k) (p : Partitioned U)
    (inside : ∀ g, (D g).M \ U g ⊆ (D g).center)
    (A B : I → Set G) (dis : ∀ g, Disjoint (A g) (B g))
    (join : ∀ g, A g ∪ B g = U g) (peace : ∀ g, (D g).Quiet C (A g) (B g))
    (po : ∀ X, Partitioned X → (∀ g, X (g, true) = A g) → (∀ g, X (g, false) = B g) →
      Efficient (exchangeable D C) X) :
    ∃ X, Perfect D C X ∧ ∀ g, X (g, true) ∪ X (g, false) = U g := by
  let X (p : I × Bool) := if p.2 then A p.1 else B p.1
  have sub (g i) : X (g,i) ⊆ U g := by
    rw [← join g]
    cases i
    · exact subset_union_right
    exact subset_union_left
  have full : Partitioned X := by
    constructor
    · rintro ⟨g,i⟩ ⟨j,t⟩ x a b
      have e := p.1 (sub g i a) (sub j t b)
      subst j
      cases i <;> cases t
      · rfl
      · exact False.elim (disjoint_left.mp (dis g) b a)
      · exact False.elim (disjoint_left.mp (dis g) a b)
      rfl
    intro x
    obtain ⟨g,m⟩ := p.2 x
    rw [← join g] at m
    exact m.elim (fun t ↦ ⟨(g, true),t⟩) (fun t ↦ ⟨(g, false),t⟩)
  refine ⟨X,⟨full,po X full (fun _ ↦ rfl) (fun _ ↦ rfl),?_⟩,join⟩
  rintro ⟨g,i⟩ ⟨j,t⟩
  by_cases eq : g = j
  · subst j
    cases i <;> cases t
    · exact le_rfl
    · exact ((D g).rank_gain (peace g).2.2.2).le
    · exact ((D g).rank_gain (peace g).2.2.1).le
    exact le_rfl
  have low : (D g).rank C i (X (j,t)) < 1 := by
    apply (D g).center_low hk
    rw [(D g).view_private]
    exact fun _ x ↦ inside g ⟨x.2,fun u ↦ eq (p.1 u (sub j t x.1))⟩
  have high : 1 ≤ (D g).rank C i (X (g,i)) := by
    cases i
    · exact (peace g).2.1
    exact (peace g).1
  exact ((D g).rank_gain (low.trans_le high)).le

theorem Supply.route (s : Supply D C) (hk : 0 < k) {U : I → Set G}
    (p : Partitioned U) (h : ∀ g, (D g).Shape C (U g)) :
    ∃ X, Perfect D C X ∧ ∀ g, X (g, true) ∪ X (g, false) = U g := by
  classical
  choose A B dis join peace lock _ using fun g ↦
    (D g).shape_split hk (s.mark g) (s.sep g) (h g)
  apply combine_plan hk p _ A B dis join peace
  · intro X full l r
    apply retains_efficient full
    intro i
    rw [l,r]; exact lock i
  intro g
  rcases h g with ⟨m,_⟩|v
  · exact fun _ x ↦ False.elim (x.2 (m x.1))
  exact v.2.2.1

omit [Finite I] in
lemma Supply.paired (s : Supply D C) (hk : 0 < k) {S : Set I} {a : I}
    (free : a ∉ S) (e : C ≃ S × Bool) :
    ∃ U, Partitioned U ∧ ∀ g, (D g).Shape C (U g) := by
  classical
  have exists_one (g : I) : ∃ x, x ∈ (D g).center :=
    (ncard_pos (toFinite _)).mp (by rw [center_size]; omega)
  choose w mark using exists_one
  let dest (i : I) (x : G) := if i ∈ S ∧ x = w i then a else i
  let U (g : I) : Set G := {x | (∃ h : x ∈ C, (e ⟨x,h⟩).1.val = g) ∨
    ∃ i, x ∈ (D i).M ∧ dest i x = g}
  have pub {x g} (m : x ∈ C) : x ∈ U g ↔ (e ⟨x,m⟩).1.val = g := by
    refine ⟨fun h ↦ ?_,fun h ↦ .inl ⟨m,h⟩⟩
    rcases h with ⟨_,t⟩|⟨i,t,_⟩
    · exact t
    exact False.elim (disjoint_left.mp (s.sep i) t m)
  have priv {x i g} (m : x ∈ (D i).M) : x ∈ U g ↔ dest i x = g := by
    refine ⟨fun h ↦ ?_,fun h ↦ .inr ⟨i,m,h⟩⟩
    rcases h with ⟨t,_⟩|⟨j,t,y⟩
    · exact False.elim (disjoint_left.mp (s.sep i) m t)
    have eq : i = j := by
      by_contra ne
      exact disjoint_left.mp (s.apart ne) m t
    rwa [eq]
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · intro i j x h t
    rcases s.cover x with m|⟨g,m⟩
    · exact ((pub m).mp h).symm.trans ((pub m).mp t)
    exact ((priv m).mp h).symm.trans ((priv m).mp t)
  · intro x
    rcases s.cover x with m|⟨g,m⟩
    · exact ⟨_,(pub m).mpr rfl⟩
    exact ⟨_,(priv m).mpr rfl⟩
  intro g
  by_cases gs : g ∈ S
  · have ne : a ≠ g := fun h ↦ free (h.symm ▸ gs)
    have core : U g ∩ (D g).M = (D g).M \ {w g} := by
      ext x
      by_cases m : x ∈ (D g).M
      · simp [priv (g := g) m,dest,gs,ne,m]
      simp [m]
    let f (i : Bool) := (e.symm (⟨g,gs⟩,i)).val
    have eq : U g ∩ C = range f := by
      ext x
      constructor
      · intro t
        have v := (pub t.2).mp t.1
        have r : (e ⟨x,t.2⟩).1 = ⟨g,gs⟩ := Subtype.ext v
        refine ⟨(e ⟨x,t.2⟩).2,?_⟩
        unfold f
        rw [← r,Prod.mk.eta,e.symm_apply_apply]
      rintro ⟨i,rfl⟩
      have m : f i ∈ C := (e.symm _).property
      exact ⟨(pub m).mpr (by simp [f]),m⟩
    have inj : Injective f := fun i j h ↦
      congrArg Prod.snd (e.symm.injective (Subtype.ext h))
    have size : (U g ∩ (D g).M).ncard = 4 * k + 2 := by
      rw [core,ncard_sdiff_singleton_of_mem (mark g).1,(D g).size]
      omega
    refine .inr ⟨by rw [eq,ncard_range_of_injective inj]; simp,?_,?_,by omega,size.le⟩
    · rintro x (⟨t,_⟩|⟨i,t,h⟩)
      · exact .inr t
      unfold dest at h
      split at h
      · exact False.elim (ne h)
      exact .inl (h ▸ t)
    intro x t
    by_cases b : x = w g
    · exact b.symm ▸ mark g
    exact False.elim (t.2 ((core.symm.subset ⟨t.1,b⟩).1))
  refine .inl ⟨fun x t ↦ (priv t).mpr (by simp [dest,gs]),disjoint_left.mpr ?_⟩
  intro x y m
  have eq := (pub m).mp y
  exact gs (eq ▸ (e ⟨x,m⟩).1.property)

theorem Supply.even_iff [Nonempty I] (s : Supply D C) (hk : 0 < k)
    (even : Even C.ncard) :
    (∃ X, Perfect D C X) ↔ C.ncard + 2 ≤ 2 * Nat.card I := by
  classical
  refine ⟨fun ⟨_,h⟩ ↦ s.exact_cap h,fun h ↦ ?_⟩
  obtain ⟨n,eq⟩ := even
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Set I)) (n := n)
    (by rw [ncard_univ]; omega)
  obtain ⟨a,_,free⟩ := Set.not_subset.mp
    (show ¬ (univ : Set I) ⊆ S from fun t ↦ by
      have := ncard_le_ncard t; rw [ncard_univ] at this; omega)
  let := Fintype.ofFinite C
  let := Fintype.ofFinite S
  let e : C ≃ S × Bool := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_prod,
      Nat.card_coe_set_eq,Nat.card_coe_set_eq,size]
    simp; omega)
  obtain ⟨_,p,v⟩ := s.paired hk free e
  obtain ⟨X,t,_⟩ := s.route hk p v
  exact ⟨X,t⟩

end FairMany.PairBlock
