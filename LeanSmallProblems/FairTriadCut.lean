module

public import LeanSmallProblems.FairTriad

/-! A two-colour cut on the residual layer. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing

variable {G : Type*} [Finite G] {s : ℕ} {P A B : Set G}

def layerAt (P : Set G) (s : ℕ) (A : Set G) := A ⊆ P ∧ A.ncard = s

/-- A predicate constant across disjoint pairs is constant on the
whole layer when there is room for one extra good. -/
lemma connected (big : 2 * s + 1 ≤ P.ncard) (D : Set G → Prop)
    (step : ∀ A B, layerAt P s A → layerAt P s B → Disjoint A B → D A → D B)
    (a : layerAt P s A) (b : layerAt P s B) (da : D A) : D B := by
  classical
  obtain ⟨C,⟨c,d⟩,mn⟩ := Set.Finite.exists_minimalFor
    (fun C : Set G ↦ (C \ B).ncard) {C | layerAt P s C ∧ D C} (toFinite _) ⟨A,a,da⟩
  by_cases h : C ⊆ B
  · rwa [← eq_of_subset_of_ncard_le h (b.2.trans c.2.symm).le]
  obtain ⟨x,u,v⟩ := not_subset.mp h
  obtain ⟨y,e,f⟩ := not_subset.mp (show ¬ B ⊆ C from
    fun z ↦ h (eq_of_subset_of_ncard_le z (c.2.trans b.2.symm).le).symm.subset)
  let T := insert y (C \ {x})
  have sub : T ⊆ insert y C := insert_subset_insert sdiff_subset
  have t : layerAt P s T := by
    refine ⟨sub.trans (insert_subset (b.1 e) c.1),?_⟩
    unfold T
    rw [ncard_insert_of_notMem (show y ∉ C \ {x} from fun z ↦ f z.1),
      ncard_sdiff_singleton_of_mem u,c.2]
    have := (ncard_pos (s := C) (by toFinite_tac)).mpr ⟨x,u⟩
    rw [c.2] at this
    omega
  have := ncard_le_ncard_sdiff_add_ncard P (insert y C)
  have size := ncard_insert_le y C
  rw [c.2] at size
  obtain ⟨W,w,r⟩ := exists_subset_card_eq (by omega : s ≤ (P \ insert y C).ncard)
  have z : layerAt P s W := ⟨w.trans sdiff_subset,r⟩
  have dw := step C W c z (disjoint_left.mpr fun _ i j ↦ (w j).2 (.inr i)) d
  have dt := step W T z t (disjoint_left.mpr fun _ i j ↦ (w i).2 (sub j)) dw
  have dec : (T \ B).ncard < (C \ B).ncard := by
    refine ncard_lt_ncard ?_ (toFinite _)
    constructor
    · rintro _ ⟨rfl|p,q⟩
      · exact False.elim (q e)
      exact ⟨p.1,q⟩
    intro eq
    rcases (eq (show x ∈ C \ B from ⟨u,v⟩)).1 with rfl|p
    · exact v e
    exact p.2 rfl
  exact False.elim (dec.not_ge (mn (j := T) ⟨t,dt⟩ dec.le))

variable {I R : Type*} [LinearOrder R] {u : I → Set G → R} {F : I → Set G}
  {M : I → I → Set G} {k b : ℕ} {i j l : I} {X : Set G}

def allWant (u : I → Set G → R) (M : I → I → Set G) (k : ℕ) (i j : I) (P : Set G) :=
  ∀ A, layerAt P (depth k M i) A → wants u M i j A

variable (r : Rows u k b F M)
include r

lemma one_colour (t : Trio i j l) (pay : u i (F i) ≤ u i X) (sub : P ⊆ M i i)
    (avoid : Disjoint X P) (big : 2 * depth k M i + 1 ≤ P.ncard)
    (room : X.ncard + 2 * depth k M i + 1 < Nat.card G) :
    allWant u M k i j P ∨ allWant u M k i l P := by
  by_cases a : ∃ A, layerAt P (depth k M i) A ∧ wants u M i j A
  · obtain ⟨A,h,w⟩ := a
    left
    intro B e
    refine connected big (wants u M i j) ?_ h e w
    intro U V v z d g
    apply (claim r t (z.1.trans sub) z.2).resolve_right
    intro q
    have := block r t pay g q (avoid.mono_right v.1) (avoid.mono_right z.1) d
    rw [v.2,z.2] at this
    omega
  right
  intro B e
  exact (claim r t (e.1.trans sub) e.2).resolve_left fun q ↦ a ⟨B,e,q⟩

/-- A full one-colour layer forces a large union of two owners'
bundles, and normally a further item outside both. -/
lemma count_cut (p : P ⊆ M i i) (w : allWant u M k i j P)
    (less : depth k M i < (M j j).ncard)
    (small : (M i j).ncard + 1 < (M j j).ncard) (ne : i ≠ j) :
    P.ncard + (M j j).ncard + 2 ≤ Nat.card G + depth k M i := by
  have cut : (P ∩ M j j).ncard < depth k M i := by
    by_contra! many
    obtain ⟨A,a,c⟩ := exists_subset_card_eq many
    have gain := w A ⟨a.trans inter_subset_left,c⟩
    have high := (r.h.row i).base j
    have strict : u j (F j) < u j A := high.trans_lt gain
    exact strict.not_ge ((r.h.row j).pieces ⟨a.trans inter_subset_right,fun z ↦ by
      have := ncard_le_ncard z; omega⟩)
  obtain ⟨x,v,z⟩ := escapes r ((r.h.row i).base j) small
  have lim := ncard_le_card (insert x (P ∪ M j j))
  rw [ncard_insert_of_notMem (by
    rintro (a|a)
    · exact ne ((r.h.row i).part.1 (p a) v)
    exact z a)] at lim
  have := ncard_union_add_ncard_inter P (M j j)
  omega

end FairMany.Triad
