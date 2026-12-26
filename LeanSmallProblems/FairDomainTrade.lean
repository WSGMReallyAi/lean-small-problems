module

public import LeanSmallProblems.FairDomainLevels

/-! Promotion for an arbitrary set of people while protecting the same
specified spare items. No exchange axiom for the profile is used. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

variable [Finite G]

theorem Can.add (a : Can u F S T Z (s + 1)) (hu : ∀ l, StrictMono (u l))
    (e : i ∈ S) (d : Z.ncard ≤ s) : Can u F S (insert i T) Z s := by
  obtain ⟨X,⟨x,g,m⟩,t,l⟩ := can_iff.mp a
  have r := ncard_sdiff_add_ncard_of_subset g
  obtain ⟨p,w,b⟩ := (ncard_pos (s := Free X \ Z) (by toFinite_tac)).mp (by omega)
  have s' : insert p (X i) ⊆ X i ∪ Free X :=
    insert_subset (Or.inr w) subset_union_left
  have c := hu i (ssubset_insert (w i))
  obtain ⟨Y,y,o,h,n,z,v⟩ := Space.put (u := u) (F := X) x s' (fun _ _ ↦ le_rfl) c.le
  have f : Z ⊆ Free Y := by
    intro a b'
    refine z ⟨Or.inr (g b'),?_⟩
    rintro (rfl|t)
    · exact b b'
    exact g b' _ t
  have q : Witness (pay u F S) Z Y :=
    ⟨y,f,fun j ↦ ⟨fun e' ↦ ((m j).1 e').trans (o j),fun g ↦
      (n j (fun r ↦ g (r.symm ▸ e))).trans ((m j).2 g)⟩⟩
  rw [ncard_insert_of_notMem (w i)] at v
  refine can_iff.mpr ⟨Y,q,?_,by omega⟩
  rintro j (rfl|t')
  · exact ⟨e,by rw [h]; exact ((m _).1 e).trans_lt c⟩
  exact ⟨(t t').1,lt_of_lt_of_le (t t').2 (o j)⟩

lemma L.protected (l : L u F S T Z s) : Z.ncard ≤ s := by
  obtain ⟨_,x,_,r⟩ := l.realize
  exact (ncard_le_ncard x.2.1).trans r.le

variable [Finite I]

theorem Can.group (a : Can u F S T Z s) (hu : ∀ l, StrictMono (u l))
    (e : E ⊆ S) (d : Z.ncard ≤ r) (g : r + E.ncard ≤ s) :
    Can u F S (E ∪ T) Z r := by
  classical
  induction E, toFinite E using Set.Finite.induction_on generalizing r with
  | empty =>
    rw [empty_union]
    exact a.mono Subset.rfl Subset.rfl (by omega)
  | @insert i E n _ ih =>
    rw [ncard_insert_of_notMem n] at g
    rw [insert_union]
    exact (ih (fun _ y ↦ e (Or.inr y)) (r := r + 1) (by omega) (by omega)).add
      hu (e (Or.inl rfl)) d

theorem L.lipschitz (l : L u F S T Z s) (p : L u F S E Z r)
    (hu : ∀ j, StrictMono (u j)) : s ≤ r + (E \ T).ncard := by
  by_contra! e
  have d := l.att.group hu (E := E \ T) (sdiff_subset.trans p.att.sub) (r := r + 1)
    (by have := p.protected; omega) (by omega)
  exact (Nat.not_succ_le_self r) (p.top _ (d.mono
    (fun i u' ↦ or_iff_not_imp_right.mpr fun w ↦ ⟨u',w⟩)
    Subset.rfl le_rfl))

theorem Height.spend (p : Height u F S D Z s h) (hu : ∀ i, StrictMono (u i))
    (a : Z.ncard ≤ s) (b : h < (S ∩ D).ncard) (x : Witness (pay u F S) Z X)
    (r : s ≤ (Free X).ncard) :
    (gains u F (S ∩ D) X).ncard + (Free X).ncard ≤ h + s := by
  classical
  let T := gains u F (S ∩ D) X
  have e : T.ncard ≤ h := p.top _ ⟨X,x,fun _ ↦ trivial,le_rfl,r⟩
  have t : T ⊆ S ∩ D := gains_sub
  have c : Can u F S T Z (Free X).ncard :=
    can_iff.mpr ⟨X,x,fun _ y ↦ ⟨y.1.1,y.2⟩,le_rfl⟩
  have m := ncard_sdiff_add_ncard_of_subset t
  obtain ⟨E,f,g⟩ := exists_subset_card_eq
    (show h + 1 - T.ncard ≤ ((S ∩ D) \ T).ncard by omega)
  change T.ncard + _ ≤ _
  by_contra! w
  have d := c.group hu (E := E) (fun _ v ↦ (f v).1.1) a (by omega)
  have y : E ∪ T ⊆ D := fun _ r ↦ r.elim (fun v ↦ (f v).1.2) (fun v ↦ (t v).2)
  have u' := p.top _ (floor_sets.mpr ⟨E ∪ T,y,rfl,d⟩)
  have z : Disjoint E T := disjoint_left.mpr fun _ i j ↦ (f i).2 j
  rw [ncard_union_eq z] at u'
  omega

theorem Height.tight (p : Height u F S D Z s h) (hu : ∀ i, StrictMono (u i))
    (a : Z.ncard ≤ s) (b : h < (S ∩ D).ncard) :
    Joint u F (any I G) S D Z h s := by
  obtain ⟨X,x,g,r⟩ := p.realize
  have := p.spend hu a b x r
  exact ⟨X,x,fun _ ↦ trivial,g,by omega⟩

theorem Height.trade (p : Height u F S D Z s h) (q : Height u F S D Z r t)
    (hu : ∀ i, StrictMono (u i)) (a : Z.ncard ≤ s) (w : s ≤ r) :
    h = (S ∩ D).ncard ∨ t + r ≤ h + s := by
  rcases p.bound.eq_or_lt with e|e
  · exact Or.inl e
  obtain ⟨X,x,g,v⟩ := q.realize
  have := p.spend hu a e x (w.trans v)
  exact Or.inr (by omega)

end FairMany.Domain
