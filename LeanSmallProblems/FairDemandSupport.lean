module

public import LeanSmallProblems.FairDemandIndependent
public import Mathlib.Basic.Finite.Prod

/-! Drop all non-envious observers. Every remaining nonempty coordinate
can carry an independent bit, even with the envy graph fixed. -/
@[expose] public section
namespace FairMany.Deletion
open Set

variable {I : Type} {p : Table I} {E : I → Set I}

def support (p : Table I) (j : I) := {i | 0 < p j {i}}

def Acyclic (E : I → Set I) :=
  ∀ A : Set I, A.Nonempty → ∃ i ∈ A, ∀ j ∈ A, i ∉ E j

lemma Valid.acyclic (v : Valid p) : Acyclic (support p) := by
  simpa [Acyclic,support] using v.sink

lemma Acyclic.self (e : Acyclic E) (j : I) : j ∉ E j := by
  obtain ⟨i,h,t⟩ := e {j} (singleton_nonempty _)
  rw [mem_singleton_iff] at h
  subst i
  exact t j rfl

variable [Finite I]

theorem Valid.reduce (v : Valid p) (j : I) (S : Set I) :
    p j S = p j (S ∩ support p j) := by
  classical
  let Z := S \ support p j
  let := Fintype.ofFinite Z
  have a : Z ⊆ ⋃ i : Z, ({i.val} : Set I) := fun i h ↦ mem_iUnion.mpr ⟨⟨i,h⟩,rfl⟩
  have zero (i : Z) : p j {i.val} = 0 := Nat.eq_zero_of_not_pos i.property.2
  have b := ((v.rows j).mono a).trans ((v.rows j).union_le _)
  simp only [zero,Finset.sum_const_zero] at b
  have s : S ⊆ S ∩ support p j ∪ Z := by unfold Z; grind
  exact le_antisymm (((v.rows j).mono s).trans
    (((v.rows j).add _ _).trans (by omega))) ((v.rows j).mono inter_subset_left)

namespace Bits
abbrev Blocks (I : Type) := I × Goods I

def fixed (j : I) : Set (Blocks I) := {x | x.1 = j}

noncomputable def joint (E : I → Set I) (B : I → Set (Set I)) : Table I :=
  fun j S ↦ table j (B j) j (S ∩ E j)

noncomputable def jointKey (E : I → Set I) (B : I → Set (Set I)) : Masks I (Blocks I) :=
  fun j S ↦ Prod.mk j '' key j (B j) j (S ∩ E j)

omit [Finite I] in
lemma joint_support (e : Acyclic E) (B : I → Set (Set I)) :
    support (joint E B) = E := by
  classical
  ext j i
  by_cases h : i ∈ E j
  · have t : i ≠ j := fun w ↦ e.self j (w ▸ h)
    have b : ({i} : Set I) \ {j} = {i} := by ext; simp; grind
    simp [support,joint,table,single,b,price,h]
  have a : ({i} : Set I) ∩ E j = ∅ := by ext; simp; grind
  simp [support,joint,table,single,a,price,h]

lemma joint_valid (e : Acyclic E) (B : I → Set (Set I)) : Valid (joint E B) := by
  constructor
  · intro j
    have r := (row j (B j)).single_valid.rows j
    refine ⟨Nat.eq_zero_of_le_zero ((r.mono inter_subset_left).trans_eq r.own),
      fun _ _ a ↦ r.mono (inter_subset_inter a Subset.rfl),?_⟩
    intro A C
    unfold joint
    rw [union_inter_distrib_right]
    exact r.add _ _
  have h : Acyclic (support (joint E B)) := by rw [joint_support e]; exact e
  simpa [Acyclic,support] using h

lemma joint_fits (E : I → Set I) (B : I → Set (Set I)) :
    Fits (joint E B) fixed (jointKey E B) := by
  have inj (j : I) : Function.Injective (Prod.mk j : Goods I → Blocks I) := by
    intro a b; simp
  constructor
  · rintro j S _ ⟨a,_,rfl⟩; rfl
  · intro j S
    rw [jointKey,ncard_image_of_injective _ (inj j)]
    exact (fits j (B j)).size _ _
  · intro j D _
    let L := Prod.mk j ⁻¹' D
    have s : covered (jointKey E B) j D ∩ E j ⊆ covered (key j (B j)) j L := by
      rintro i ⟨⟨S,a,b⟩,c⟩
      exact ⟨S ∩ E j,⟨a,c⟩,fun x h ↦ b ⟨x,h,rfl⟩⟩
    exact (((row j (B j)).single_valid.rows j).mono s).trans
      ((cost j (B j) L).trans (preimage_size (inj j) D))
  intro i h
  have a : (i,Sum.inl i) ∈ fixed i := rfl
  rw [h] at a
  exact False.elim a

theorem all_bits (e : Acyclic E) :
    Nat.card (Blocks I) = 4 * Nat.card I ^ 2 ∧ Partitioned (fixed (I := I)) ∧
      ∀ B : I → Set (Set I), support (joint E B) = E ∧ Realizes (joint E B) fixed ∧
        ∀ j S, S ⊆ E j → S.Nonempty →
          (Nat.card I + S.ncard < joint E B j S ↔ S ∈ B j) := by
  have x : Partitioned (fixed (I := I)) :=
    ⟨fun _ _ _ a b ↦ Eq.trans (Eq.symm a) b,fun g ↦ ⟨g.1,rfl⟩⟩
  refine ⟨?_,x,fun B ↦ ⟨joint_support e B,(joint_fits E B).realize
    (joint_valid e B) x,fun j S h a ↦ ?_⟩⟩
  · rw [Blocks,Nat.card_prod,count,pow_two]; ac_rfl
  rw [joint,inter_eq_left.mpr h]
  exact read_bit j _ _ a (fun t ↦ e.self j (h t))

end Bits
end FairMany.Deletion
