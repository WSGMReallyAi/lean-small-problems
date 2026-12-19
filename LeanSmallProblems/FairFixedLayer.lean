module

public import LeanSmallProblems.FairResponsive

/-! A test entirely on the k-th layer and a separate bottom test
only at the upper endpoint. -/
@[expose] public section
namespace FairMany
open Set

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite G]
  {v : Set G → R} {u : I → Set G → R} {w : G → L} {k : ℕ}

/-- Retain all common goods when padding the small package and
shortening the large one. -/
lemma OnLayer.separated (ord : OnLayer v w k) (hu : StrictMono v) :
    SeparatedLayer v w k := by
  intro A C a c low
  have := ncard_le_ncard (subset_union_right (s := A) (t := C))
  obtain ⟨P,ap,sub,sz⟩ := exists_subsuperset_card_eq
    (subset_union_left (s := A) (t := C)) a (by omega)
  have := ncard_le_ncard (inter_subset_left (s := P) (t := C))
  obtain ⟨D,keep,dc,cnt⟩ := exists_subsuperset_card_eq
    (inter_subset_right (s := P) (t := C)) (by omega : (P ∩ C).ncard ≤ k) (by omega)
  refine ⟨D,⟨dc,fun h ↦ by have := ncard_le_ncard h; omega⟩,
    (hu.monotone ap).trans (ord.compare (sz.trans cnt.symm) cnt ?_)⟩
  intro x p y q
  exact low x ((sub p.1).resolve_right (fun h ↦ p.2 (keep ⟨p.1,h⟩))) y (dc q.1)

variable [Finite I] [Nonempty I]

/-- No agreement on any preferences below size k. At m = n + 2k,
a bottom (k+1)-set also has to be weakly worst among (k+1)-sets. -/
theorem fixed_layer (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (w : G → L)
    (ord : ∀ i, OnLayer (u i) w k)
    (bottom : Nat.card G = Nat.card I + 2 * k → ∀ i, BottomLayer (u i) w k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  layer_bound hu hk m w (fun i ↦ (ord i).separated (hu i))
    (fun h ↦ bottom (le_antisymm m h))

theorem below_twice (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G < Nat.card I + 2 * k) (w : G → L)
    (ord : ∀ i, OnLayer (u i) w k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  fixed_layer hu hk m.le w ord (fun e ↦ False.elim (m.ne e))

theorem ten_layer (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (w : G → L)
    (ord : ∀ i, ∀ P : Set G, P.ncard = 4 → ∀ x ∉ P, ∀ y ∉ P, w x ≤ w y →
      u i (insert x P) ≤ u i (insert y P))
    (bottom : Nat.card G = Nat.card I + 10 → ∀ i, BottomLayer (u i) w 5) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  fixed_layer hu (by omega) (by omega) w (fun i P e ↦ ord i P (by omega))
    (fun e ↦ bottom (by omega))

end FairMany
