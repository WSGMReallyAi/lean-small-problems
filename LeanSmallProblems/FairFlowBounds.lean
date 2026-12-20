module

public import LeanSmallProblems.FairFlowWings

/-! Necessary inequalities for an arbitrary partition into group stocks.
Only the last, small-stock inequality uses exact envy-freeness. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}

/-- A prescription specifies the exact pool of each group. Only central
goods may leave their group. -/
structure Network (D : I → PairBlock G k) (a : I) (U : I → Set G) : Prop where
  full : Partitioned U
  token : (D a).z ∈ U a
  central : ∀ g, (D g).M \ U g ⊆ (D g).center

def Matches (D : I → PairBlock G k) (a : I) (U : I → Set G)
    (X : I × Bool → Set G) : Prop :=
  (D a).z ∈ X (a,true) ∧ ∀ g, X (g,true) ∪ X (g,false) = U g

structure ValidAt (D : I → PairBlock G k) (a : I) (U : I → Set G) (l : ℕ) : Prop where
  home : U a ⊆ insert (D a).z (D a).M
  small : (U a).ncard ≤ 4 * k + 2
  pure : ∀ g, g ≠ a → U g ⊆ (D g).M ∨ (D g).M ⊆ U g
  bound : ∀ g, g ≠ a → (U a).ncard + (U g).ncard ≤ 2 * (4 * k + 3)
  thin : ∀ g, g ≠ a → (U g).ncard ≤ 4 * k + 1 →
    4 * k + 4 ≤ (U g).ncard + l ∨
    ((l = 0 → (U g).ncard ≤ 4 * k) ∧ (U g).ncard + 2 * (U a).ncard ≤ 2 * (5 * k + 4))

abbrev Valid (D : I → PairBlock G k) (a : I) (U : I → Set G) := ValidAt D a U 0

lemma Network.wings (u : Network D a U) (g : I) (i : Bool) : (D g).W i ⊆ U g := by
  intro x h
  by_contra n
  have t := (u.central g ⟨(D g).sub i h,n⟩).2
  cases i
  · exact t (.inr h)
  exact t (.inl h)

variable [Finite G]

omit [Finite G] in
lemma light_bound (P : PairBlock G k) {A B : Set G} (i : Bool)
    (a : A ⊆ P.M) (d : Disjoint A B)
    (l : P.level i A = 1) (r : P.level (!i) B = 1)
    (f : P.score (!i) A ≤ P.score (!i) B) : A.ncard ≤ 2 * k := by
  by_contra! big
  have w := P.own_wing r
  have c : A ⊆ P.T (!i) := fun _ h ↦ ⟨a h,fun t ↦ disjoint_left.mp d h (w t)⟩
  have m := P.middle (!i) (A := A) ⟨by rw [Bool.not_not]; exact P.own_wing l,
    by rw [count,inter_eq_self_of_subset_left c]; omega⟩
  have := P.level_le f
  omega

lemma boost (P : PairBlock G k) {A B : Set G} (i : Bool)
    (b : B ⊆ P.M) (d : Disjoint A B) (l : P.level i A = 1) :
    ∃ S, P.Improves i A B S ∧ S.ncard = k + 2 + B.ncard := by
  have w := P.own_wing l
  have dis : Disjoint (insert P.z (P.W i)) B := by
    apply disjoint_left.mpr
    rintro _ (rfl|t) y
    · exact P.outside (b y)
    exact disjoint_left.mp d (w t) y
  have lt := P.gain i (l.trans_lt (lt_of_lt_of_le (by decide : 1 < 3)
    (P.token i (A := insert P.z (P.W i)) Subset.rfl)))
  refine ⟨insert P.z (P.W i) ∪ B,⟨_,_,subset_union_left,subset_union_right,
    dis,lt.le,le_rfl,.inl lt⟩,?_⟩
  rw [ncard_union_eq dis,ncard_insert_of_notMem (fun h ↦ P.outside (P.sub i h)),P.small]

lemma Matches.mass_eq (m : Matches D a U X) (p : Feasible X) (g : I) :
    mass X g = (U g).ncard := by rw [← m.2 g,ncard_union_eq (pair_dis p g)]; rfl

variable [Finite I]

theorem Network.basic (u : Network D a U) (d : Family D) (w : Weak D X)
    (m : Matches D a U X) :
    U a ⊆ insert (D a).z (D a).M ∧ (U a).ncard ≤ 4 * k + 2 ∧
    (∀ g, g ≠ a → U g ⊆ (D g).M ∨ (D g).M ⊆ U g) ∧
    ∀ g, g ≠ a → (U a).ncard + (U g).ncard ≤ 2 * (4 * k + 3) := by
  have none (g : I) (miss : ¬ (D g).M ⊆ U g) : U g ⊆ insert (D g).z (D g).M := by
    rw [← m.2] at miss ⊢
    exact union_subset (d.no_transit w.1 w.2.1 miss true)
      (d.no_transit w.1 w.2.1 miss false)
  have pure (g : I) (ne : g ≠ a) : U g ⊆ (D g).M ∨ (D g).M ⊆ U g := by
    by_cases h : (D g).M ⊆ U g
    · exact .inr h
    left
    intro x t
    exact (mem_insert_iff.mp (none g h t)).resolve_left
      fun e ↦ ne (u.full.1 t ((e.trans (d.common g a)).symm ▸ u.token))
  have bound (g) (ne : g ≠ a) : (U a).ncard + (U g).ncard ≤ 2 * (4 * k + 3) := by
    rw [← m.mass_eq w.1.1,← m.mass_eq w.1.1]
    exact d.pair_bound w m.1 ne
  have miss : ¬ (D a).M ⊆ U a := by
    rw [← m.2]
    exact must_lose w.1 w.2.1 w.2.2 m.1
  refine ⟨none a miss,?_,pure,bound⟩
  obtain ⟨x,h,n⟩ := Set.not_subset.mp miss
  obtain ⟨g,t⟩ := u.full.2 x
  have ne : g ≠ a := fun e ↦ n (e ▸ t)
  have no : x ∉ (D g).M := fun e ↦ disjoint_left.mp (d.apart ne) e h
  have s := (pure g ne).resolve_left fun e ↦ no (e t)
  have big := ncard_lt_ncard (show (D g).M ⊂ U g from ⟨s,fun e ↦ no (e t)⟩)
  rw [(D g).size] at big
  have := bound g ne
  omega

theorem Network.necessary (u : Network D a U) (d : Family D) (e : Exact D X)
    (m : Matches D a U X) (hk : 0 < k) : Valid D a U := by
  obtain ⟨h,s,pure,bound⟩ := u.basic d e.weak m
  refine ⟨h,s,pure,bound,?_⟩
  intro g ne small
  right
  have sub := (pure g ne).resolve_right fun t ↦ by
    have := ncard_le_ncard t
    rw [(D g).size] at this
    omega
  have dis := pair_dis e.1.1 g
  have f := e.2.2 (g,true) (g,false)
  have t := e.2.2 (g,false) (g,true)
  have stop : ¬ (D g).Improves true (X (g,true)) (X (g,false)) (U g) := by
    intro o
    have q := (d.limit e.weak m.1 ne (offer (i := true) o)).2
      (fun y ↦ (D g).outside (sub y))
    exact q.ne (m.mass_eq e.1.1 g)
  obtain ⟨l,r⟩ := (D g).force_wings hk sub (u.wings g) dis (m.2 g) small f t stop
  have a' : X (g,true) ⊆ (D g).M := subset_union_left.trans ((m.2 g).subset.trans sub)
  have b' : X (g,false) ⊆ (D g).M := subset_union_right.trans ((m.2 g).subset.trans sub)
  have left := light_bound (D g) true a' dis l r t
  have right := light_bound (D g) false b' dis.symm r l f
  obtain ⟨S,first,x⟩ := boost (D g) true b' dis l
  obtain ⟨T,second,y⟩ := boost (D g) false a' dis.symm r
  have c := (d.limit e.weak m.1 ne (offer (i := true) first)).1
  have v := (d.limit e.weak m.1 ne (offer (i := false) second)).1
  rw [m.mass_eq e.1.1] at c v
  have total := m.mass_eq e.1.1 g
  unfold mass at total c v
  omega

end FairMany.PairBlock
