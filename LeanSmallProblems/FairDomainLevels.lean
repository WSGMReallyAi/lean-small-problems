module

public import LeanSmallProblems.FairDomainJoint

/-! L is indexed by all prescribed gains. H is indexed by all requested
reserves and all groups on which gains are counted. These are relations:
an impossible request has no maximum, not a spurious value zero. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

structure L (u : I → Set G → R) (F : I → Set G) (S T : Set I) (Z : Set G) (s : ℕ) :
    Prop where
  att : Can u F S T Z s
  top : ∀ r, Can u F S T Z r → r ≤ s

structure Height (u : I → Set G → R) (F : I → Set G) (S D : Set I) (Z : Set G)
    (s h : ℕ) : Prop where
  att : Floor u F (any I G) S D Z h s
  top : ∀ t, Floor u F (any I G) S D Z t s → t ≤ h

lemma L.at (p : L u F S T Z s) : Can u F S T Z r ↔ r ≤ s :=
  ⟨p.top r,fun w ↦ p.att.mono Subset.rfl Subset.rfl w⟩

lemma L.realize (p : L u F S T Z s) :
    ∃ X, Witness (pay u F S) Z X ∧ T ⊆ gains u F S X ∧ (Free X).ncard = s := by
  obtain ⟨X,x,g,r⟩ := can_iff.mp p.att
  exact ⟨X,x,g,le_antisymm (p.top _ (can_iff.mpr ⟨X,x,g,le_rfl⟩)) r⟩

lemma L.antitone (a : L u F S T Z s) (p : L u F S E A r)
    (e : T ⊆ E) (v : Z ⊆ A) : r ≤ s := a.top _ (p.att.mono e v le_rfl)

lemma Height.at (p : Height u F S D Z s h) :
    Floor u F (any I G) S D Z t s ↔ t ≤ h := by
  refine ⟨p.top t,?_⟩
  intro r
  obtain ⟨X,x,w,e,g⟩ := p.att
  exact ⟨X,x,w,r.trans e,g⟩

lemma Height.realize (p : Height u F S D Z s h) :
    ∃ X, Witness (pay u F S) Z X ∧ (gains u F (S ∩ D) X).ncard = h ∧ s ≤ (Free X).ncard := by
  obtain ⟨X,x,g,r,e⟩ := p.att
  exact ⟨X,x,le_antisymm (p.top _ ⟨X,x,g,le_rfl,e⟩) r,e⟩

lemma Height.antitone (x : Height u F S D Z s h) (y : Height u F S D A r t)
    (e : s ≤ r) (v : Z ⊆ A) : t ≤ h := by
  obtain ⟨X,⟨a,b,c⟩,g,d,f⟩ := y.att
  exact x.top _ ⟨X,⟨a,v.trans b,c⟩,g,d,e.trans f⟩

lemma all_pay : Witness (pay u F univ) ∅ X ↔ Feasible X ∧ Meets u F X := by
  constructor
  · rintro ⟨x,_,m⟩
    exact ⟨x,fun i ↦ (m i).1 (mem_univ _)⟩
  rintro ⟨x,m⟩
  exact ⟨x,empty_subset _,fun i ↦ ⟨fun _ ↦ m i,fun h ↦ False.elim (h (mem_univ _))⟩⟩

lemma all_can : Can u F univ T ∅ 0 ↔ supports u F T := by
  rw [can_iff]
  constructor
  · rintro ⟨X,x,t,_⟩
    exact ⟨X,(all_pay.mp x).1,(all_pay.mp x).2,fun _ v ↦ (t v).2⟩
  rintro ⟨X,x,m,t⟩
  exact ⟨X,all_pay.mpr ⟨x,m⟩,fun i g ↦ ⟨mem_univ _,t i g⟩,Nat.zero_le _⟩

lemma all_stock :
    L u F univ ∅ ∅ s ↔ Space.Room u F s ∧ Space.Cap u F s := by
  constructor
  · intro t
    obtain ⟨X,x,_,r⟩ := can_iff.mp t.att
    refine ⟨⟨X,(all_pay.mp x).1,(all_pay.mp x).2,r⟩,?_⟩
    exact fun Y y g ↦ t.top _ (can_iff.mpr ⟨Y,all_pay.mpr ⟨y,g⟩,empty_subset _,le_rfl⟩)
  rintro ⟨⟨Y,y,m,r⟩,c⟩
  refine ⟨can_iff.mpr ⟨Y,all_pay.mpr ⟨y,m⟩,empty_subset _,r⟩,?_⟩
  intro t b
  obtain ⟨X,x,_,v⟩ := can_iff.mp b
  exact v.trans (c _ (all_pay.mp x).1 (all_pay.mp x).2)

variable [Finite I]

lemma Height.bound (p : Height u F S D Z s h) : h ≤ (S ∩ D).ncard := by
  obtain ⟨X,_,_,g,_⟩ := p.att
  exact g.trans (ncard_le_ncard gains_sub)

theorem height [Finite G] (p : Can u F S ∅ Z s) (D : Set I) :
    ∃ h, Height u F S D Z s h := by
  obtain ⟨X,x,_,f⟩ := can_iff.mp p
  obtain ⟨Y,⟨y,t⟩,a⟩ := Set.Finite.exists_maximalFor
    (fun Y ↦ (gains u F (S ∩ D) Y).ncard)
    {Y | Witness (pay u F S) Z Y ∧ s ≤ (Free Y).ncard}
    (by toFinite_tac) ⟨X,x,f⟩
  refine ⟨_,⟨Y,y,fun _ ↦ trivial,le_rfl,t⟩,?_⟩
  rintro r ⟨W,w,_,b,c⟩
  exact b.trans (le_of_not_gt fun m ↦ m.not_ge (a (j := W) ⟨w,c⟩ m.le))

variable [Finite G]

omit [Finite I] in
theorem level (p : Can u F S T Z r) : ∃ s, L u F S T Z s := by
  obtain ⟨s,⟨_,a⟩,b⟩ := Set.Finite.exists_maximalFor id
    {t | t ≤ Nat.card G ∧ Can u F S T Z t}
    ((finite_Iic _).subset fun _ e ↦ e.1) ⟨r,p.fits,p⟩
  exact ⟨s,a,fun t v ↦ le_of_not_gt fun g ↦ g.not_ge (b (j := t) ⟨v.fits,v⟩ g.le)⟩

theorem slice : Floor u F (any I G) S D Z h s ↔
    ∃ T ⊆ D, T.ncard = h ∧ ∃ r, L u F S T Z r ∧ s ≤ r := by
  rw [floor_sets]
  constructor
  · rintro ⟨T,d,e,t⟩
    obtain ⟨r,n⟩ := level (show Can u F S T Z s from t)
    exact ⟨T,d,e,r,n,n.top s t⟩
  rintro ⟨T,d,e,r,n,t⟩
  exact ⟨T,d,e,n.at.mpr t⟩

theorem Height.formula (p : Height u F S D Z s h) :
    t ≤ h ↔ ∃ T ⊆ D, T.ncard = t ∧ ∃ r, L u F S T Z r ∧ s ≤ r :=
  p.at.symm.trans slice

end FairMany.Domain
