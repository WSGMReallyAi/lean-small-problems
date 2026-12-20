module

public import LeanSmallProblems.FairSceneMatrix

/-! One local width per target captures all overlap restrictions on bundle size. -/
@[expose] public section
namespace FairMany.Deletion
open Set Function
variable {I G H : Type} {p : Table I} {X : I → Set G} {K : Masks I G} {f : Set I → ℕ}

structure Witness (f : Set I → ℕ) (W : Set I → Set H) : Prop where
  size : ∀ S, (W S).ncard = f S
  cost : ∀ D : Set H, f {i | ∃ S, i ∈ S ∧ W S ⊆ D} ≤ D.ncard

def Room (f : Set I → ℕ) (m : ℕ) :=
  ∃ H : Type, Finite H ∧ Nat.card H = m ∧ ∃ W : Set I → Set H, Witness f W

open Classical in
noncomputable def width (f : Set I → ℕ) :=
  if h : ∃ m, Room f m then Nat.find h else 0

lemma Room.minimal {m : ℕ} (r : Room f m) : width f ≤ m := by
  classical
  have h : ∃ m, Room f m := ⟨m,r⟩
  rw [width,dite_eq_left h]
  exact Nat.find_min' h r

lemma Room.attain {m : ℕ} (r : Room f m) : Room f (width f) := by
  classical
  have h : ∃ m, Room f m := ⟨m,r⟩
  rw [width,dite_eq_left h]
  exact Nat.find_spec h

lemma Room.lower {m : ℕ} (r : Room f m) : f univ ≤ m := by
  obtain ⟨H,h,rfl,W,w⟩ := r
  rw [← w.size]
  exact ncard_le_card _

lemma Fits.room [Finite G] (h : Fits p X K) (v : Valid p) (j : I) :
    Room (p j) (X j).ncard := by
  let g : X j → G := Subtype.val
  have inj : Injective g := Subtype.val_injective
  refine ⟨X j,inferInstance,Nat.card_coe_set_eq _,fun S ↦ g ⁻¹' K j S,fun S ↦ ?_,fun D ↦ ?_⟩
  · rw [ncard_preimage_of_injective_subset_range inj (fun x a ↦
      ⟨⟨x,h.sub j S a⟩,rfl⟩),h.size]
  have a : {i | ∃ S, i ∈ S ∧ g ⁻¹' K j S ⊆ D} ⊆ covered K j (g '' D) := by
    rintro i ⟨S,b,c⟩
    exact ⟨S,b,fun x m ↦ ⟨⟨x,h.sub j S m⟩,c m,rfl⟩⟩
  have sub : g '' D ⊆ X j := by rintro _ ⟨x,_,rfl⟩; exact x.property
  exact ((v.rows j).mono a).trans ((h.cost _ _ sub).trans_eq (ncard_image_of_injective _ inj))

lemma Room.place [Finite G] {m : ℕ} (r : Room f m) (mono : Monotone f)
    (A : Set G) (a : m ≤ A.ncard) :
    ∃ W : Set I → Set G, (∀ S, W S ⊆ A) ∧ Witness f W := by
  classical
  obtain ⟨H,h,rfl,W,w⟩ := r
  let := Fintype.ofFinite H
  let := Fintype.ofFinite A
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := H) (β := A)
    (by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact a)
  let g (x) := (e x).val
  have inj : Injective g := Subtype.val_injective.comp e.injective
  refine ⟨fun S ↦ g '' W S,fun S ↦ ?_,fun S ↦ ?_,fun D ↦ ?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact (e x).property
  · rw [ncard_image_of_injective _ inj,w.size]
  refine le_trans (mono ?_) ((w.cost (g ⁻¹' D)).trans (preimage_size inj D))
  rintro i ⟨S,b,c⟩
  exact ⟨S,b,fun x m ↦ c ⟨x,m,rfl⟩⟩

variable [Finite I] [Finite G]

lemma Valid.room (v : Valid p) (j : I) : Room (p j) (width (p j)) :=
  ((chunk_fits v).room v j).attain

theorem fixed_width (x : Partitioned X) (p : Table I) :
    Realizes p X ↔ Valid p ∧ (∀ j, width (p j) ≤ (X j).ncard) ∧
      ∀ i, X i = ∅ → ∀ j, p j {i} = (X j).ncard := by
  rw [fixed_iff x]
  constructor
  · rintro ⟨v,K,h⟩
    refine ⟨v,fun j ↦ (h.room v j).minimal,fun i e j ↦ ?_⟩
    rw [← h.size,Subset.antisymm (h.sub _ _) (h.empty i e j {i} rfl)]
  rintro ⟨v,b,c⟩
  choose K sub w using fun j ↦ (v.room j).place (v.rows j).mono (X j) (b j)
  refine ⟨v,K,sub,fun j ↦ (w j).size,fun j D _ ↦ (w j).cost D,?_⟩
  intro i e j S a
  have le := ((v.rows j).mono (singleton_subset_iff.mpr a)).trans_eq ((w j).size S).symm
  rw [c i e j] at le
  exact (eq_of_subset_of_ncard_le (sub j S) le).symm.subset

end FairMany.Deletion
