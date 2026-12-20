module

public import LeanSmallProblems.FairLabelRange
public import LeanSmallProblems.FairAccessTest

/-! Personal lists for the paired valuations. The dummy label in each
block only reads the activation bit, never the identity of a good. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C A B F H : Set G}
  {E : I × Bool → Set G} (P : PairBlock G k)

open Classical in
noncomputable def mask (F A : Set G) :=
  if (A ∩ F).Nonempty then insert P.z A else A \ {P.z}

noncomputable def tier (F : Set G) (i : Bool) (A : Set G) := P.level i (P.mask F A)

noncomputable def listed (F : Set G) (i : Bool) (A : Set G) : Extension.Value :=
  toLex (P.tier F i A,toLex (P.localSize A,A.ncard))

noncomputable def personal (D : I → PairBlock G k) (E : I × Bool → Set G)
    (p : I × Bool) := (D p.1).listed (E p) p.2

lemma mask_z : P.z ∈ P.mask F A ↔ (A ∩ F).Nonempty := by
  unfold mask; split <;> simp_all

lemma mask_eq (F A : Set G) : P.mask F A ∩ P.M = A ∩ P.M := by
  ext x
  by_cases h : x = P.z
  · subst x; simp [P.outside]
  unfold mask; split <;> simp [h]

lemma tier_retag {x : G} (out : x ∉ P.M) (i : Bool) :
    P.tier {x} i A = (P.retag x out).level i A := by
  classical
  have iff (S : Set G) (sub : S ⊆ P.M) : S ⊆ P.mask {x} A ↔ S ⊆ A := by
    have m := P.mask_eq {x} A
    exact ⟨fun t ↦ ((subset_inter t sub).trans m.subset).trans inter_subset_left,
      fun t ↦ ((subset_inter t sub).trans m.symm.subset).trans inter_subset_left⟩
  have count_eq : P.count i (P.mask {x} A) = P.count i A := by
    have e : P.mask {x} A ∩ P.T i = A ∩ P.T i := by
      have h : P.T i ⊆ P.M := sdiff_subset
      rw [← inter_eq_self_of_subset_right h,← inter_assoc,P.mask_eq,inter_assoc]
    rw [count,e,count]
  have eq : insert P.z (P.W i) ⊆ P.mask {x} A ↔ insert x (P.W i) ⊆ A := by
    rw [insert_subset_iff,insert_subset_iff,iff _ (P.sub i),P.mask_z]
    simp
  unfold tier level
  refine if_congr (iff _ sdiff_subset) rfl ?_
  refine if_congr (by rw [count_eq]; rfl) rfl ?_
  refine if_congr eq rfl ?_
  refine if_congr (by
    unfold Middle
    rw [count_eq]
    exact and_congr (iff _ (P.sub (!i))) Iff.rfl) rfl ?_
  exact if_congr (iff _ (P.sub i)) rfl rfl

lemma listed_retag {x : G} (out : x ∉ P.M) (i : Bool) (A : Set G) :
    P.listed {x} i A = (P.retag x out).score i A := by
  rw [listed,P.tier_retag out]; rfl

lemma listed_pool (m : P.z ∈ C) (i : Bool) (A : Set G) :
    P.listed C i A = P.pooled C i A := by
  have e : P.mask C A = P.view C A := by
    unfold mask view
    split
    · rfl
    rename_i n
    exact Subset.antisymm sdiff_subset (fun x a ↦ ⟨a,fun t ↦
      n ⟨x,a,(mem_singleton_iff.mp t).symm ▸ m⟩⟩)
  rw [listed,tier,e]; rfl

variable [Finite G]

lemma tier_mono (i : Bool) (p : A ∩ P.M ⊆ B)
    (h : (A ∩ F).Nonempty → (B ∩ H).Nonempty) : P.tier F i A ≤ P.tier H i B := by
  apply P.level_mono
  · rw [P.mask_eq]
    exact ((subset_inter p inter_subset_right).trans (P.mask_eq H B).symm.subset).trans
      inter_subset_left
  exact fun t ↦ P.mask_z.mpr (h (P.mask_z.mp t))

lemma listed_le (i : Bool) (p : A ∩ P.M ⊆ B)
    (h : (A ∩ F).Nonempty → (B ∩ H).Nonempty) (c : A.ncard ≤ B.ncard) :
    P.listed F i A ≤ P.listed H i B := by
  have l : P.localSize A ≤ P.localSize B := ncard_le_ncard (subset_inter p inter_subset_right)
  rcases (P.tier_mono i p h).eq_or_lt with e|e
  · refine Prod.Lex.toLex_le_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_le_toLex.mpr ?_⟩)
    exact l.eq_or_lt.elim (fun q ↦ .inr ⟨q,c⟩) .inl
  exact (Prod.Lex.toLex_lt_toLex.mpr (.inl e)).le

lemma listed_strict (F : Set G) (i : Bool) : StrictMono (P.listed F i) := by
  intro A B h
  have t := P.tier_mono (F := F) (H := F) i (inter_subset_left.trans h.1)
    (fun m ↦ m.mono (inter_subset_inter h.1 Subset.rfl))
  have l : P.localSize A ≤ P.localSize B :=
    ncard_le_ncard (inter_subset_inter h.1 Subset.rfl)
  rcases t.eq_or_lt with e|e
  · refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr ?_⟩)
    exact l.eq_or_lt.elim (fun q ↦ .inr ⟨q,ncard_lt_ncard h⟩) .inl
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl e)

lemma personal_respects (D : I → PairBlock G k) (E : I × Bool → Set G) :
    Access.Respects (personal D E) (stocks D) E (fun _ ↦ 1) := by
  intro i A B p t c
  apply (D i.1).listed_le _ p _ c
  intro m
  change min 1 (A ∩ E i).ncard ≤ min 1 (B ∩ E i).ncard at t
  have := (ncard_pos (toFinite _)).mpr m
  exact (ncard_pos (toFinite _)).mp (by omega)

end FairMany.PairBlock
