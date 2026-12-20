module

public import LeanSmallProblems.FairSceneMenu

/-! Binary labels let a single market carry many partitions. -/
@[expose] public section
namespace FairMany.Deletion.Code
open Set Sum Function

variable {I T C : Type} {b : ℕ} {p : T → Table I}

abbrev Goods (I C : Type) (b : ℕ) :=
  (I × Set I × Fin b) ⊕ (C × I × I × Fin (2 * b + 1))

def owner (r : T → C → Bool) (t : T) : Goods I C b → I
  | inl (j,_,_) => j
  | inr (c,j,l,_) => if r t c then j else l

def block (b : ℕ) (r : T → C → Bool) (t : T) (j : I) : Set (Goods I C b) :=
  {x | owner r t x = j}

lemma full (b : ℕ) (r : T → C → Bool) (t : T) :
    Partitioned (block (I := I) b r t) :=
  ⟨fun _ _ _ a d ↦ Eq.trans (Eq.symm a) d,fun x ↦ ⟨owner r t x,rfl⟩⟩

def masks (b : ℕ) (p : T → Table I) (t : T) (j : I) (S : Set I) : Set (Goods I C b) :=
  (fun a : Fin b ↦ inl (j,S,a)) '' {a | a.val < p t j S}

variable [Finite I] [Finite C] [Nonempty C] {r : T → C → Bool}

omit [Finite I] [Finite C] [Nonempty C] in
lemma mask_size (bound : ∀ t j S, p t j S ≤ b) (t : T) (j : I) (S : Set I) :
    (masks (C := C) b p t j S).ncard = p t j S := by
  let g (a : Fin (p t j S)) : Goods I C b := inl (j,S,Fin.castLE (bound t j S) a)
  have e : masks b p t j S = range g := by
    ext x
    constructor
    · rintro ⟨a,h,rfl⟩; exact ⟨⟨a,h⟩,rfl⟩
    rintro ⟨a,rfl⟩
    exact ⟨Fin.castLE (bound t j S) a,a.isLt,rfl⟩
  have inj : Injective g := by intro a d; simp [g]
  rw [e,ncard_range_of_injective inj,Nat.card_fin]

omit [Finite I] [Finite C] in
lemma cross {G : Type} [Finite G] {m : ℕ} (f : C → I → I → Fin m → G)
    (inj : Injective r) (one : ∀ c j l, Injective (f c j l))
    (Y : T → I → Set G) (pay : ∀ t c j l a, f c j l a ∈ Y t (if r t c then j else l))
    (t : T) (j : I) (s : T) (l : I) (d : t ≠ s ∨ j = l) :
    m ≤ (Y t j ∩ Y s l).ncard := by
  classical
  obtain ⟨c,h⟩ : ∃ c, r t c ≠ r s c ∨ j = l := by
    by_contra! h
    exact d.elim (fun g ↦ g (inj (funext fun a ↦ (h a).1))) (h (Classical.arbitrary C)).2
  let g := if r t c then f c j l else f c l j
  have u : range g ⊆ Y t j ∩ Y s l := by
    rintro _ ⟨a,rfl⟩
    have p := pay t c j l a
    have q := pay s c j l a
    have z := pay t c l j a
    have w := pay s c l j a
    cases e : r t c <;> cases v : r s c <;> simp_all [g]
  have v : Injective g := by unfold g; split <;> apply one
  have z := ncard_le_ncard u
  rw [ncard_range_of_injective v,Nat.card_fin] at z
  exact z

lemma wide (b : ℕ) (inj : Injective r) (t : T) (j : I) (s : T) (l : I)
    (d : t ≠ s ∨ j = l) : 2 * b < (block b r t j ∩ block b r s l).ncard :=
  cross (m := 2 * b + 1) (fun c i k a ↦ inr (c,i,k,a)) inj
    (by intro c i k a e; simp) (block b r) (fun _ _ _ _ _ ↦ rfl) t j s l d

theorem frame (inj : Injective r) (v : ∀ t, Valid (p t))
    (bound : ∀ t j S, p t j S ≤ b) :
    Frame (block b r) p (masks b p) b := by
  refine ⟨full b r,v,fun t ↦ ?_,bound,wide b inj⟩
  have dis (j) : Feasible (masks (C := C) b p t j) := by
    rintro S R _ ⟨a,_,rfl⟩ ⟨d,_,e⟩
    simp only [inl.injEq,Prod.mk.injEq] at e
    exact e.2.1.symm
  refine ⟨?_,mask_size bound t,fun j D _ ↦ disjoint_cost (v t) (mask_size bound t) dis j D,?_⟩
  · rintro j S _ ⟨a,h,rfl⟩; rfl
  intro i e
  have z := wide b inj t i t i (.inr rfl)
  simp [e] at z

def supply (n b c : ℕ) := n * (2 ^ n * b) + c * (n * (n * (2 * b + 1)))

omit [Nonempty C] in
theorem count (I C : Type) [Finite I] [Finite C] (b : ℕ) :
    Nat.card (Goods I C b) = supply (Nat.card I) b (Nat.card C) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite C
  simp [Goods,supply,Nat.card_eq_fintype_card,Fintype.card_set]

end FairMany.Deletion.Code
