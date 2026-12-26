module

public import LeanSmallProblems.FairSpacePanel

/-! One spare item no longer requires a bound on the number of
simultaneous strict utility gains. The only remaining case has a
shortage at every person, with a prescribed owner of a large package. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def privateSet (u : I → Set G → R) (F : I → Set G) (D : Set I) :=
  neighborhood u F D \ neighborhood u F Dᶜ

structure Large (u : I → Set G → R) (F : I → Set G) (k : ℕ) (i : I) (X : I → Set G) :
    Prop extends Panel u F {i} X where
  bad : Fails u X k (X i)
  size : (X i).ncard = k + 2

variable [Finite I] [Finite G]

omit [Finite G] in
lemma scarce (v : ∀ l, u l ∅ < u l (F l)) (g : ∀ q, Short u F q) (d : D.Nonempty) :
    (privateSet u F D).ncard < D.ncard := by
  obtain ⟨q,b⟩ := d
  obtain ⟨_,Y,y,z⟩ := net v (g q)
  let N := privateSet u F D
  have pick (a : ↥N) : ∃ j ∈ D \ {q}, Y j = {a.val} := by
    obtain ⟨i,_,w⟩ := a.property.1
    obtain ⟨j,_,s,t⟩ := z i (g i) _ w
    have r : j ∈ D := by
      by_contra p
      exact a.property.2 ⟨j,p,by rw [← t]; exact y _⟩
    exact ⟨j,⟨r,s⟩,t⟩
  choose f p e using pick
  have inj : Function.Injective f := fun l j v ↦ Subtype.ext
    (singleton_eq_singleton_iff.mp ((e l).symm.trans ((congrArg Y v).trans (e j))))
  have t := ncard_le_ncard (show range f ⊆ D \ {q} from range_subset_iff.mpr p)
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at t
  exact t.trans_lt (ncard_lt_ncard (show D \ {q} ⊂ D from
    ⟨sdiff_subset,fun r ↦ (r b).2 rfl⟩))

theorem Final.panel (z : Final u F H 1) (l : Cap u F 1) (v : ∀ j, u j ∅ < u j (F j))
    (c : ∀ j, Enough u F j (k + 1)) (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (g : (tightGroup u F)ᶜ.Nonempty)
    (x : Panel u H (tightGroup u H)ᶜ X) : UniformEF k u X := by
  intro i
  by_contra y
  have t : i ∈ tightGroup u H := z.short l v c hu hk x.part.1 x.base y
  exact prevent (z.live v) (z.cap (c i) (by rwa [← z.same])) hu hk x
    (notMem_compl_iff.mpr t) Subset.rfl (by rwa [z.same]) m y

variable [Nonempty I]

theorem one (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (g : ∃ q, ¬ Short u F q) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ UniformEF k u X := by
  by_cases d : Tight u F
  · obtain ⟨X,x,p,t,w,_⟩ := d.fair hu hk b.cap
    exact ⟨X,x,p,t,w⟩
  obtain ⟨Y,y,w,a⟩ := b.slack d
  obtain ⟨H,z⟩ := final b.pos l ⟨Y,y,w,(ncard_pos (by toFinite_tac)).mpr a⟩
  obtain ⟨X,x⟩ := Front.panel hu z.att (tightGroup u H)ᶜ
  exact ⟨X,x.part,x.po,fun j ↦ (z.rise j).trans (x.base j),
    z.panel l b.pos b.cap hu hk m g x⟩

theorem private_test (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (d : D.Nonempty)
    (t : D.ncard ≤ (privateSet u F D).ncard) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ UniformEF k u X := by
  apply one hu hk b l m
  by_contra! a
  exact (scarce b.pos a d).not_ge t

theorem everyone (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    (∀ i, Short u F i) ∧ (∀ D : Set I, D.Nonempty → (privateSet u F D).ncard < D.ncard)
      ∧ ∀ i, ∃ X, Large u F k i X := by
  have all (i) : Short u F i := by
    by_contra y
    obtain ⟨X,x,p,_,w⟩ := one hu hk b l m ⟨i,y⟩
    exact n ⟨X,x,p,w⟩
  refine ⟨all,fun _ d ↦ scarce b.pos all d,?_⟩
  intro i
  obtain ⟨X,x⟩ := Front.panel hu b.att {i}
  obtain ⟨j,e⟩ := not_forall.mp (show ¬ UniformEF k u X from fun w ↦ n ⟨X,x.part,x.po,w⟩)
  have g : (tightGroup u F)ᶜ ⊆ {i} := fun j d ↦ False.elim (d (all j))
  have eq : j = i := by
    by_contra z
    exact prevent b.pos (b.cap j) hu hk x z g (singleton_nonempty _) m e
  subst j
  have f : Fails u X k (X i) := e
  have a := fail_large hu f
  have t := l.bound x.part.1 (fun j _ ↦ x.base j) (b.cap i)
  obtain ⟨q,d,w⟩ := outside b.pos x.part.1 x.base a hk m
  refine ⟨X,x,f,?_⟩
  by_contra b'
  exact leave_one hu (by omega) d (fun j ↦ (w j (all j)).le.trans (x.base j)) f

end FairMany.Space
