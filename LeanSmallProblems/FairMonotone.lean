module

public import LeanSmallProblems.FairObservers

/-! Universal existence at a single size and its exact monotonicity
in supply and deletion budget. No order in the population is assumed. -/
@[expose] public section
namespace FairMany
open Set Function Extension

abbrev Guaranteed (I G : Type*) (k : ℕ) :=
  Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k)

def Universal (n m k : ℕ) := Guaranteed (Fin n) (Fin m) k

variable {I J G H : Type*} [Finite I] [Finite J] [Finite G] [Finite H]
  [Nonempty I] [Nonempty J] {n m k l M : ℕ}

/-- A bijection on participants and an injection on goods suffice.
In particular the larger market may have arbitrarily many extra goods. -/
theorem restrict_grouped {b : ℕ} (h : Grouped b J H k)
    (people : Nat.card I = Nat.card J) (goods : Nat.card G ≤ Nat.card H) (budget : k ≤ l) :
    Grouped b I G l := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  simp only [Nat.card_eq_fintype_card] at people goods
  let f := Fintype.equivOfCardEq people
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le goods
  apply cover_iff.mpr
  intro u hu
  let r := Nat.card H + 1
  let v j := rank g (u (f.symm j)) r
  obtain ⟨Y,p,po,fair⟩ := h.solve (u := v) (fun j ↦ rank_strict (hu _))
  have sub : Restriction u v f g Y := restrict (r := r)
    (fun _ j _ ↦ f.surjective j) (by simp [v])
    (fun _ ↦ Nat.lt_succ_of_le (ncard_le_card _))
  obtain ⟨X,a,b,c⟩ := sub.grouped (b := b) (k := k) f.injective g.injective p po fair
  refine ⟨X,a,b,fun j S size ↦ ?_⟩
  obtain ⟨D,e,t,w⟩ := c j S size
  exact ⟨D,e,t.trans budget,w⟩

theorem restrict_guarantee (h : Guaranteed J H k)
    (people : Nat.card I = Nat.card J) (goods : Nat.card G ≤ Nat.card H) (budget : k ≤ l) :
    Guaranteed I G l := by
  apply (all_observers (b := Nat.card J) people.le).mp
  exact restrict_grouped ((all_observers (le_refl (Nat.card J))).mpr h) people goods budget

theorem Universal.at_size (h : Universal n m k)
    (people : Nat.card I = n) (goods : Nat.card G ≤ m) : Guaranteed I G k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (people ▸ Nat.card_pos (α := I))
  exact restrict_guarantee (J := Fin n) (H := Fin m) h
    (by rwa [Nat.card_fin]) (by rwa [Nat.card_fin]) le_rfl

theorem universal_iff (people : Nat.card I = n) (goods : Nat.card G = m) :
    Universal n m k ↔ Guaranteed I G k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (people ▸ Nat.card_pos (α := I))
  exact ⟨fun h ↦ h.at_size people goods.le,
    fun h ↦ restrict_guarantee h (by rw [people,Nat.card_fin])
      (by rw [goods,Nat.card_fin]) le_rfl⟩

theorem Universal.mono (h : Universal n m k) (pos : 0 < n) (a : M ≤ m) (b : k ≤ l) :
    Universal n M l := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pos
  exact restrict_guarantee (I := Fin n) (G := Fin M) (J := Fin n) (H := Fin m)
    h rfl (by simpa only [Nat.card_fin] using a) b

theorem Universal.solve {R : Type*} [LinearOrder R] {u : I → Set G → R}
    (h : Universal n m k) (people : Nat.card I = n) (goods : Nat.card G ≤ m)
    (hu : ∀ i, StrictMono (u i)) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X :=
  (h.at_size people goods).solve hu

theorem allSizes_top : AllSizes M k ↔ ∀ n, 0 < n → Universal n M k := by
  constructor
  · intro all n pos
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pos
    exact all _ _ (Nat.card_fin M).le
  intro top I G _ _ _ small
  exact (top _ (Nat.card_pos (α := I))).at_size rfl small

/-- An actual obstruction can be taken normalized, integer valued,
and with diminishing marginal returns. -/
theorem not_universal_iff (pos : 0 < n) :
    ¬ Universal n m k ↔ ∃ u : Fin n → Set (Fin m) → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pos
  unfold Universal Guaranteed
  rw [cover_iff_dr]
  simp only [not_forall,exists_prop]
  rfl

end FairMany
