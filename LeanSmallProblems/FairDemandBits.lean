module

public import LeanSmallProblems.FairDemandRules
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Prod

/-! Independent coalition bits on a common set of just 4n goods. -/
@[expose] public section
namespace FairMany.Deletion.Bits
open Set Sum
variable {I : Type}

abbrev Goods (I : Type) := I ⊕ (I ⊕ (I × Bool))

def owner (j : I) : Goods I → I
  | inl i => i
  | inr _ => j

def allot (j i : I) := {g | owner j g = i}

lemma full (j : I) : Partitioned (allot j) :=
  ⟨fun _ _ _ a b ↦ Eq.trans (Eq.symm a) b,fun g ↦ ⟨owner j g,rfl⟩⟩

open Classical in
noncomputable def tag (S : Set I) (i : I) : Goods I := inr (inr (i,decide (i ∈ S)))

def data (i : I) : Goods I := inr (inl i)

noncomputable def base (A S : Set I) := data '' A ∪ range (tag S)

open Classical in
noncomputable def code (j : I) (B : Set (Set I)) (S : Set I) :=
  if S = ∅ then ∅ else if S ∈ B then insert (inl j) (base S S) else base S S

open Classical in
noncomputable def price (B : Set (Set I)) (S : Set I) :=
  if S = ∅ then 0 else S.ncard + Nat.card I + if S ∈ B then 1 else 0

lemma lower {i : I} {S : Set I} (a : i ∈ S) (j : I) (B : Set (Set I)) :
    base S S ⊆ code j B S := by
  have e : S ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨i,a⟩
  unfold code
  simp only [e,↓reduceIte]
  split
  · exact subset_insert _ _
  exact Subset.rfl

lemma unique_tag {S T A : Set I} (h : range (tag T) ⊆ base A S) : T = S := by
  classical
  ext i
  rcases h (mem_range_self i) with ⟨x,_,e⟩|⟨x,e⟩
  · simp [data,tag] at e
  simp only [tag,inr.injEq,Prod.mk.injEq] at e
  obtain ⟨rfl,q⟩ := e
  simpa using congrArg (· = true) q.symm

variable [Finite I]

theorem count (I : Type) [Finite I] : Nat.card (Goods I) = 4 * Nat.card I := by
  simp only [Goods,Nat.card_sum,Nat.card_prod,show Nat.card Bool = 2 by simp]
  omega

lemma base_size (A S : Set I) : (base A S).ncard = A.ncard + Nat.card I := by
  have d : Disjoint (data '' A) (range (tag S)) := by
    rw [disjoint_left]
    rintro _ ⟨i,_,rfl⟩ ⟨a,e⟩
    simp [data,tag] at e
  have e : Function.Injective (tag S) := by
    intro a b h
    simp only [tag,inr.injEq,Prod.mk.injEq] at h
    exact h.1
  have f : Function.Injective (data (I := I)) := by
    intro a b; simp [data]
  rw [base,ncard_union_eq d,ncard_image_of_injective _ f,ncard_range_of_injective e]

lemma code_size (j : I) (B : Set (Set I)) (S : Set I) :
    (code j B S).ncard = price B S := by
  have a : inl j ∉ base S S := by simp [base,tag,data]
  unfold price code
  split_ifs <;> simp [ncard_insert_of_notMem a,base_size]

lemma row (j : I) (B : Set (Set I)) : Row j (fun S ↦ price B (S \ {j})) := by
  classical
  constructor
  · simp [price]
  · intro A C h
    dsimp only
    have s : A \ {j} ⊆ C \ {j} := sdiff_subset_sdiff_left h
    by_cases e : A \ {j} = C \ {j}
    · rw [e]
    have := ncard_lt_ncard (show A \ {j} ⊂ C \ {j} from ⟨s,fun t ↦ e (Subset.antisymm s t)⟩)
    have z : C \ {j} ≠ ∅ := by intro w; rw [w,ncard_empty] at this; omega
    unfold price
    split_ifs <;> omega
  intro A C
  rw [union_sdiff_distrib]
  by_cases e : A \ {j} = ∅
  · simp [e,price]
  by_cases w : C \ {j} = ∅
  · simp [w,price]
  have : Nonempty I := ⟨j⟩
  have := Nat.card_pos (α := I)
  have := ncard_union_le (A \ {j}) (C \ {j})
  unfold price
  split_ifs <;> omega

end FairMany.Deletion.Bits
