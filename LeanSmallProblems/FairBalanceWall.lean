module

public import LeanSmallProblems.FairBalanceGate

/-! If every demand is obstructed, count only held items that
participate in some actual demand and lie on that recipient's cut.
Equality determines both the item transfers and a demand for each item. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

variable {a : G}

def Traced (u : I → Set G → R) (W X : I → Set G) (k : ℕ) (i : I) :=
  {z | ∃ q A, Scale.Claim u X k q i A ∧ z ∈ A ∧ z ∈ Gate W X i {q}}

noncomputable def Drag (u : I → Set G → R) (W X : I → Set G) (k : ℕ) (i : I) :=
  Excess W (Path W X i ∅)ᶜ + Loss W X {i} (Path W X i ∅) +
    (Gate W X i ∅ \ Traced u W X k i).ncard

lemma traced_gate (hu : ∀ j, StrictMono (u j)) :
    Traced u W X k i ⊆ Gate W X i ∅ := by
  rintro _ ⟨q,A,f,_,v⟩
  exact gate_antitone (show i ∉ ({q} : Set I) from (f.ne hu).symm) (empty_subset _) v

variable [Finite G]

theorem Blocked.large (b : Blocked u W X k i) (hu : ∀ j, StrictMono (u j))
    (f : Fails u X k (X i)) :
    k < (Traced u W X k i).ncard := by
  by_contra! t
  have s := (traced_gate hu (W := W) (X := X) (i := i) (k := k)).trans gate_sub
  have := ncard_sdiff_add_ncard_of_subset s
  have := fail_large hu f
  obtain ⟨A,h,g⟩ := exists_subset_card_eq
    (show (X i).ncard - k ≤ (X i \ Traced u W X k i).ncard by omega)
  obtain ⟨q,l⟩ := Space.strict f (s := (X i).ncard - k) (by omega) (h.trans sdiff_subset) g
  obtain ⟨z,d,v⟩ := b _ _ l
  exact (h d).2 ⟨q,A,l,d,v⟩

variable [Finite I]

theorem traced_count (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (x : Feasible X) (e : ∀ j, (W j).Nonempty) (k : ℕ) (i : I) :
    (Traced u W X k i).ncard + (Free W).ncard + Nat.card I + Drag u W X k i =
      Nat.card G + 1 := by
  have := gate_count w x e (notMem_empty i)
  have := ncard_sdiff_add_ncard_of_subset (traced_gate hu (W := W) (X := X) (k := k) (i := i))
  unfold Drag
  omega

theorem Blocked.threshold (b : Blocked u W X k i) (hu : ∀ j, StrictMono (u j))
    (w : Feasible W) (x : Feasible X) (e : ∀ j, (W j).Nonempty)
    (f : Fails u X k (X i)) :
    Nat.card I + k + (Free W).ncard + Drag u W X k i ≤ Nat.card G := by
  have := b.large hu f
  have := traced_count hu w x e k i
  omega

theorem Blocked.saturated (b : Blocked u W X k i) (hu : ∀ j, StrictMono (u j))
    (w : Feasible W) (x : Feasible X) (e : ∀ j, (W j).Nonempty)
    (f : Fails u X k (X i)) (m : Nat.card G ≤ Nat.card I + k + (Free W).ncard) :
    Nat.card G = Nat.card I + k + (Free W).ncard ∧
      (Gate W X i ∅).ncard = k + 1 ∧
      (∀ j ∉ Path W X i ∅, (W j).ncard = 1) ∧
      Tree W X {i} (Path W X i ∅) ∧ Traced u W X k i = Gate W X i ∅ := by
  have v := b.threshold hu w x e f
  have a := b.large hu f
  have c := gate_count w x e (notMem_empty i)
  have d := traced_gate hu (W := W) (X := X) (k := k) (i := i)
  have := ncard_le_ncard d
  unfold Drag at v
  refine ⟨by omega,by omega,(excess_zero (D := (Path W X i ∅)ᶜ) w e).mp (by omega),?_,
    eq_of_subset_of_ncard_le d (by omega)⟩
  exact (tree_iff x (disjoint_empty _)).mp
    (show Loss W X {i} (Path W X i ∅) = 0 by omega)

omit [Finite I] in
theorem Blocked.pin (b : Blocked u W X k i) (w : Feasible W) (hu : ∀ j, StrictMono (u j))
    (f : Fails u X k (X i)) (p : (Gate W X i ∅).ncard = k + 1)
    (t : a ∈ Gate W X i ∅) :
    ∃ q, Scale.Claim u X k q i (insert a (X i \ Gate W X i ∅)) ∧
      a ∈ Gate W X i {q} ∧ a ∉ W q := by
  have s : Gate W X i ∅ ⊆ X i := gate_sub
  have g := ncard_sdiff_add_ncard_of_subset s
  have := fail_large hu f
  have n : a ∉ X i \ Gate W X i ∅ := fun h ↦ h.2 t
  obtain ⟨q,l⟩ := Space.strict f (s := (X i).ncard - k) (by omega)
    (insert_subset (s t) (show X i \ Gate W X i ∅ ⊆ X i from sdiff_subset))
    (by rw [ncard_insert_of_notMem n]; omega)
  obtain ⟨z,h,u'⟩ := b _ _ l
  have d : i ∉ ({q} : Set I) := (l.ne hu).symm
  have j : a ∈ Gate W X i {q} := by
    rcases h with rfl|o
    · exact u'
    exact (o.2 (gate_antitone d (empty_subset _) u')).elim
  exact ⟨q,l,j,fun r ↦ disjoint_left.mp (gate_avoid w d) j ⟨q,rfl,r⟩⟩

end FairMany.Retain
