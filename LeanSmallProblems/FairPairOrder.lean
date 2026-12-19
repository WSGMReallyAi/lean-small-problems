module

public import LeanSmallProblems.FairDouble

/-! All numbers of goods. Exceptional packages may be different for
each agent, even with no item shared by all of an agent's exceptions. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  [Nonempty I] {u : I → Set G → R} {k t a : ℕ}

/-- No relation between the two population sizes is required. -/
theorem pair_order (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t)
    (w : Set G → Set G → L) (ord : ∀ i, OrdersPairs (u i) t w) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨q⟩ := ‹Nonempty I›
  exact pair_bound (S := ∅) (p := fun _ ↦ 0) hu hk ⟨q,by simp⟩
    (by simp) (by simp) (by simpa) w (fun l _ ↦ ord l)

/-- Exceeding the common score is allowed on a pairwise intersecting
family of nonempty packages, separately for every agent. -/
def UpperExceptions (v w : Set G → R) (t : ℕ) :=
  (∀ A, A.Nonempty → A.ncard ≤ t → w A ≤ v A) ∧
    ∀ A C, TwoParts t A C → v A ≤ w A ∨ v C ≤ w C

/-- The corresponding test allowing downward deviations. -/
def LowerExceptions (v w : Set G → R) (t : ℕ) :=
  (∀ A, A.Nonempty → A.ncard ≤ t → v A ≤ w A) ∧
    ∀ A C, TwoParts t A C → w A ≤ v A ∨ w C ≤ v C

omit [Finite I] [Nonempty I] in
lemma TwoParts.sizes {A C : Set G} (h : TwoParts t A C) :
    A.ncard ≤ t ∧ C.ncard ≤ t := by
  have := (ncard_pos (by toFinite_tac)).mpr h.1
  have := (ncard_pos (by toFinite_tac)).mpr h.2.1
  have := h.2.2.2
  omega

omit [Finite I] [Nonempty I] in
theorem UpperExceptions.orders {v w : Set G → R} (h : UpperExceptions v w t) :
    OrdersPairs v t (fun A C ↦ max (w A) (w C)) := by
  intro A C B D ac bd a c b
  have lt : max (w A) (w C) < v D :=
    max_lt ((h.1 A ac.1 ac.sizes.1).trans_lt a) ((h.1 C ac.2.1 ac.sizes.2).trans_lt c)
  rcases h.2 B D bd with g|g
  · exact lt.trans_le ((b.le.trans g).trans (le_max_left _ _))
  exact lt.trans_le (g.trans (le_max_right _ _))

omit [Finite I] [Nonempty I] in
theorem LowerExceptions.orders {v w : Set G → R} (h : LowerExceptions v w t) :
    OrdersPairs v t (fun A C ↦ min (w A) (w C)) := by
  intro A C B D ac bd a c b
  have le : v D ≤ min (w B) (w D) :=
    le_min (b.le.trans (h.1 B bd.1 bd.sizes.1)) (h.1 D bd.2.1 bd.sizes.2)
  rcases h.2 A C ac with g|g
  · exact ((min_le_left _ _).trans g).trans_lt (a.trans_le le)
  exact ((min_le_right _ _).trans g).trans_lt (c.trans_le le)

theorem bonuses (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t) (w : Set G → R)
    (ord : ∀ i, UpperExceptions (u i) w t) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  pair_order hu hk m _ (fun i ↦ (ord i).orders)

theorem discounts (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t) (w : Set G → R)
    (ord : ∀ i, LowerExceptions (u i) w t) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  pair_order hu hk m _ (fun i ↦ (ord i).orders)

/-- Uniform EF2 and global PO with arbitrarily many goods. -/
theorem private_bonus (hu : ∀ i, StrictMono (u i)) (w : Set G → R)
    (up : ∀ i A, w A ≤ u i A)
    (meet : ∀ i A B, w A < u i A → w B < u i B → (A ∩ B).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 2 u Y := by
  refine bonuses (t := Nat.card G) hu le_rfl (by omega) w
    (fun i ↦ ⟨fun A _ _ ↦ up i A,?_⟩)
  intro A B ab
  by_contra! g
  obtain ⟨x,a,b⟩ := meet i A B g.1 g.2
  exact disjoint_left.mp ab.2.2.1 a b

theorem private_discount (hu : ∀ i, StrictMono (u i)) (w : Set G → R)
    (down : ∀ i A, u i A ≤ w A)
    (meet : ∀ i A B, u i A < w A → u i B < w B → (A ∩ B).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 2 u Y := by
  refine discounts (t := Nat.card G) hu le_rfl (by omega) w
    (fun i ↦ ⟨fun A _ _ ↦ down i A,?_⟩)
  intro A B ab
  by_contra! g
  obtain ⟨x,a,b⟩ := meet i A B g.1 g.2
  exact disjoint_left.mp ab.2.2.1 a b

/-- On a population-independent range, a common ordering is needed
only up to half the remaining excess. -/
theorem half_order (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + 2 * a)
    (w : Set G → L) (ord : ∀ i A B, A.ncard ≤ a → B.ncard ≤ a →
      u i A < u i B → w A < w B) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨q⟩ := ‹Nonempty I›
  exact short_order (S := ∅) (p := fun _ ↦ 0) (t := 2 * a) hu hk ⟨q,by simp⟩
    (by simp) (by simp) (by simpa) a le_rfl w (fun i _ ↦ ord i)

theorem ten_small_order (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (w : Set G → L) (ord : ∀ i A B, A.ncard ≤ 3 → B.ncard ≤ 3 →
      u i A < u i B → w A < w B) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  half_order (a := 3) hu (by omega) (by omega) w ord

end FairMany
