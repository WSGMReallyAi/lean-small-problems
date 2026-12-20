module

public import LeanSmallProblems.FairJoin

/-! Extend any obstruction by a single participant. The new goods are
valuable to every incumbent only as a sufficiently large collection. -/
@[expose] public section
namespace FairMany
open Set Function Sum

namespace Extension

variable {I G H : Type*} [Finite G] [Finite H] {k t : ℕ}

omit [Finite G] [Finite H] in
lemma outside_count (A : Set (G ⊕ H)) :
    (A \ range inl).ncard = (inr ⁻¹' A).ncard := by
  have eq : A \ range inl = inr '' (inr ⁻¹' A) := by
    ext x
    cases x <;> simp
  rw [eq,ncard_image_of_injective _ inr_injective]

/-- Any incumbent at the threshold would leave the newcomer too little
even after that incumbent's k deletions. -/
lemma below_threshold_ef {Y : I ⊕ Unit → Set (G ⊕ H)}
    {v : I ⊕ Unit → Set (G ⊕ H) → Value}
    (new : v (inr ()) = rank inr Set.ncard (Nat.card (G ⊕ H) + 1))
    (p : Feasible Y) (fair : EF k v Y)
    (cap : Nat.card H + k < 2 * t) (i : I) :
    (Y (inl i) \ range inl).ncard < t := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  rw [outside_count]
  let B : Set H := inr ⁻¹' Y (inl i)
  let C : Set H := inr ⁻¹' Y (inr ())
  have dis : Disjoint B C := disjoint_left.mpr fun _ a b ↦ inl_ne_inr (p a b)
  have total := ncard_le_card (B ∪ C)
  rw [ncard_union_eq dis] at total
  obtain ⟨D,_,d,low⟩ := fair (inr ()) (inl i)
  rw [new] at low
  have le : (B \ inr ⁻¹' D).ncard ≤ C.ncard := le_of_not_gt fun z ↦
    (rank_gain (Nat.lt_succ_of_le (ncard_le_card _)) z).not_ge low
  have := ncard_le_ncard_sdiff_add_ncard B (inr ⁻¹' D)
  have := preimage_size inr_injective D
  change B.ncard < t
  omega

lemma below_threshold {Y : I ⊕ Unit → Set (G ⊕ H)}
    {v : I ⊕ Unit → Set (G ⊕ H) → Value}
    (new : v (inr ()) = rank inr Set.ncard (Nat.card (G ⊕ H) + 1))
    (p : Feasible Y) (fair : UniformEF k v Y)
    (cap : Nat.card H + k < 2 * t) (i : I) :
    (Y (inl i) \ range inl).ncard < t :=
  below_threshold_ef new p fair.ef cap i

/-- If all the new goods were held by the newcomer, every permitted
trim would still reach the threshold for an incumbent. -/
lemma not_all_new_ef [Nonempty I] {Y : I ⊕ Unit → Set (G ⊕ H)}
    {v : I ⊕ Unit → Set (G ⊕ H) → Value} {u : I → Set G → ℕ}
    (old : ∀ i, v (inl i) = rank inl (u i) t)
    (p : Partitioned Y) (fair : EF k v Y)
    (small : ∀ i, (Y (inl i) \ range inl).ncard < t) (size : t + k ≤ Nat.card H) :
    ¬ ∀ y l, inr y ∈ Y l → l ∈ range inr := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  intro all
  have whole : inr ⁻¹' Y (inr ()) = (univ : Set H) := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨j,b⟩ := p.2 (inr y)
    obtain ⟨a,rfl⟩ := all y j b
    exact b
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨D,_,d,low⟩ := fair (inl i) (inr ())
  rw [old] at low
  apply (rank_jump (small i) (B := Y (inr ()) \ D) (w := u i) ?_).not_ge low
  rw [outside_count,preimage_sdiff,whole]
  have := ncard_le_ncard_sdiff_add_ncard univ (inr ⁻¹' D)
  rw [ncard_univ] at this
  have := preimage_size inr_injective D
  omega

lemma not_all_new [Nonempty I] {Y : I ⊕ Unit → Set (G ⊕ H)}
    {v : I ⊕ Unit → Set (G ⊕ H) → Value} {u : I → Set G → ℕ}
    (old : ∀ i, v (inl i) = rank inl (u i) t)
    (p : Partitioned Y) (fair : UniformEF k v Y)
    (small : ∀ i, (Y (inl i) \ range inl).ncard < t) (size : t + k ≤ Nat.card H) :
    ¬ ∀ y l, inr y ∈ Y l → l ∈ range inr :=
  not_all_new_ef old p fair.ef small size

/-- Thresholds may be chosen anywhere in the indicated window. -/
theorem entrant_grouped [Finite I] [Nonempty I] {b : ℕ} (pos : 0 < b)
    (cap : Nat.card H + k < 2 * t) (size : t + k ≤ Nat.card H)
    (h : Grouped b (I ⊕ Unit) (G ⊕ H) k) : Grouped b I G k := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  apply cover_iff.mpr
  intro u hu
  let r := Nat.card (G ⊕ H) + 1
  let v : I ⊕ Unit → Set (G ⊕ H) → Value :=
    Sum.elim (fun i ↦ rank inl (u i) t) (fun _ ↦ rank inr Set.ncard r)
  have old (i) : v (inl i) = rank inl (u i) t := rfl
  have new (j) : v (inr j) = rank inr Set.ncard r := rfl
  have count (_ : Unit) : StrictMono (@Set.ncard H) := fun _ _ a ↦ ncard_lt_ncard a
  have mono (j) : StrictMono (v j) := by
    cases j with
    | inl i => exact rank_strict (hu i)
    | inr a => exact rank_strict (count a)
  obtain ⟨Y,p,po,fair⟩ := h.solve mono
  have ef := Observers.ef pos (u := v) (k := k) fair
  have small := below_threshold_ef (new ()) p.1 (k := k) ef cap
  have side := no_cross hu count old new p.1 po small
    (fun _ ↦ Nat.lt_succ_of_le (ncard_le_card _))
  have clean := side.resolve_right (not_all_new_ef old p ef small size)
  exact (restrict clean old small).grouped (b := b) (k := k) inl_injective inl_injective p po fair

theorem entrant [Finite I] [Nonempty I]
    (cap : Nat.card H + k < 2 * t) (size : t + k ≤ Nat.card H)
    (h : Guaranteed (I ⊕ Unit) (G ⊕ H) k) : Guaranteed I G k := by
  let := Fintype.ofFinite I
  let b := Nat.card (I ⊕ Unit)
  apply (all_observers (by simp [b] : Nat.card I ≤ b)).mp
  exact entrant_grouped (by simp [b] : 0 < b) cap size ((all_observers le_rfl).mpr h)

end Extension

theorem add_entrant {n m k : ℕ} (pos : 0 < n) (bad : ¬ Universal n m k) :
    ¬ Universal (n+1) (m + (3 * k + 1)) k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pos
  intro all
  apply bad
  apply Extension.entrant (H := Fin (3*k+1)) (t := 2*k+1)
    (by rw [Nat.card_fin]; omega) (by rw [Nat.card_fin]; omega)
  exact all.at_size (by simp) (by simp)

end FairMany
