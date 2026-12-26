module

public import LeanSmallProblems.FairSpaceUpgrade

/-! Once all maximum stocks are calm, an agent without a shortage
cannot own a failed package at one spare. For the other owners it
suffices to protect the first group on the projected frontier. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

variable [Finite I] [Finite G]

lemma Final.large (z : Final u F H h) (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (c : ∀ j, Enough u F j (k + 1)) (hk : 0 < k)
    (x : Feasible X) (m : Meets u H X) (e : k + 1 + h ≤ (X i).ncard) :
    Short u H i := by
  have y : Meets u F X := fun j ↦ (z.rise j).trans (m j)
  obtain ⟨_,f,w,t,_,_,b⟩ :=
    trim x (fun j _ ↦ y j) (c i) (empty_subset _) (by rw [ncard_empty]; omega)
  have a : i ∈ tightGroup u F := l.large v f w (by omega) c hk (p := i) (by omega)
  change i ∈ tightGroup u H
  rwa [z.same]

lemma Final.foreign (z : Final u F H h) (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (c : ∀ j, Enough u F j (k + 1)) (hk : 0 < k)
    (x : Feasible X) (m : Meets u H X) (e : (X i).ncard = k + s)
    (r : Link u H X i a) (g : j ∈ Big X) (d : a ∈ X j) (n : i ≠ j)
    (b : h ≤ (Free X).ncard + s + ((X j).ncard - 2)) :
    Enough u H j (k + 1) := by
  obtain ⟨q,y,w⟩ := r
  have y' : Link u F X i a := ⟨q,lower_reach z.rise y,(z.rise q).trans w⟩
  have p : Meets u F X := fun j ↦ (z.rise j).trans (m j)
  obtain ⟨_,f,u',t,_,a⟩ := far_free v x p y' g d n (c j) e
    (empty_subset _) (by rw [ncard_empty]; omega)
  exact z.cap (c j) (l.large v f u' (b.trans a) c hk (p := j) (by omega))

theorem Final.small (z : Final u F H 1) (l : Cap u F 1) (v : ∀ j, u j ∅ < u j (F j))
    (c : ∀ j, Enough u F j (k + 1)) (hk : 0 < k)
    (x : Feasible X) (m : Meets u H X) (t : ¬ Short u H i)
    (e : (X i).ncard = k + 1) : ∃ a ∈ X i, Safe u H {a} := by
  have h := z.live v
  obtain ⟨a,r,w⟩ := lost m (p := i) (by change (X i).ncard ≠ 1; omega) t
  have g : (X i \ {a}).Nonempty := (ncard_pos (by toFinite_tac)).mp (by
    have := ncard_le_ncard_sdiff_add_ncard (X i) {a}
    rw [ncard_singleton] at this; omega)
  obtain ⟨b,f,n⟩ := g
  refine ⟨b,f,?_⟩
  have d : {b} ⊆ X i := singleton_subset_iff.mpr f
  have m' : a ∉ ({b} : Set G) := by simpa [eq_comm] using n
  by_cases p : a ∈ X i ∪ Free X
  · obtain ⟨Y,y,u',s,b'⟩ := local_free h x m r p d m'
    exact z.calm _ y u' (by omega) b (s rfl)
  obtain ⟨j,y,w⟩ := w.resolve_left (fun g ↦ p (Or.inr g))
  have u' : i ≠ j := fun b ↦ p (Or.inl (b.symm ▸ w))
  have a' := z.foreign l v c hk x m e r y w u' (by omega)
  obtain ⟨_,f',g',_,w',t'⟩ := far_free h x m r y w u' a' e d (ncard_singleton _).le
  exact z.calm _ f' g' (by omega) b (w' rfl)

theorem Final.short (z : Final u F H 1) (l : Cap u F 1) (v : ∀ j, u j ∅ < u j (F j))
    (c : ∀ j, Enough u F j (k + 1)) (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (x : Feasible X) (m : Meets u H X) (e : Fails u X k (X i)) : Short u H i := by
  by_contra t
  have p := fail_large hu e
  have a : (X i).ncard < k + 1 + 1 :=
    lt_of_not_ge (fun r ↦ t (z.large l v c hk x m r))
  obtain ⟨a,w,s⟩ := z.small l v c hk x m t (by omega)
  exact leave_one hu (by omega) w (fun j ↦ (s j).trans (m j)) e

theorem protect_short (v : ∀ j, u j ∅ < u j (F j)) (c : Enough u F i (k + 1))
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (x : Panel u F T X) (e : i ∉ T) (g : (tightGroup u F)ᶜ ⊆ T)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (y : Fails u X k (X i)) : k + 1 < (X i).ncard := by
  have a := fail_large hu y
  obtain ⟨l,w,z⟩ := outside v x.part.1 x.base a hk m
  by_contra! d
  obtain ⟨q,t⟩ := strict y (show (X i).ncard = k + 1 by omega)
    (singleton_subset_iff.mpr w) (ncard_singleton _)
  have b := Axis.outside hu x v c e t
  exact (z q (by by_contra a; exact b (g a))).not_ge ((x.base q).trans t.want.le)

theorem prevent (v : ∀ j, u j ∅ < u j (F j)) (c : Enough u F i (k + 1))
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (x : Panel u F T X) (e : i ∉ T) (g : (tightGroup u F)ᶜ ⊆ T) (s : T.Nonempty)
    (m : Nat.card G ≤ Nat.card I + 2 * k) : ¬ Fails u X k (X i) := by
  intro y
  have a := protect_short v c hu hk x e g m y
  obtain ⟨A,w,b⟩ := exists_subset_card_eq a.le
  have d : A ⊂ X i := ⟨w,fun t ↦ a.not_ge ((ncard_le_ncard t).trans b.le)⟩
  exact (x.outside hu s e d).not_ge (c _ b ⟨X,x.part.1,w,fun l _ ↦ x.base l⟩)

end FairMany.Space
