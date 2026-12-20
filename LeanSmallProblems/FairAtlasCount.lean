module

public import LeanSmallProblems.FairAtlasPeak

/-! Counting distinct Pareto utility vectors, including ties in preferences. -/
@[expose] public section
namespace FairMany.Atlas
open Set
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}

def vectors (u : I → Set G → R) : Set (I → R) :=
  (fun X i ↦ u i (X i)) '' {X | Partitioned X ∧ Efficient u X}

def indices (I : Type*) (m : ℕ) : Set (Set I × Set I) :=
  {p | p.1.Nonempty ∧ (p.1.ncard = m ∧ p.2 = ∅ ∨
    p.1.ncard < m ∧ ∃ i ∈ p.1, p.2 = {i})}

def tag (u : I → Set G → R) (v : I → R) : Set I × Set I :=
  let S := {i | u i ∅ < v i}
  (S,{i | i ∈ S ∧ S.ncard < Nat.card G ∧
    ∀ B, B.ncard + (S.ncard - 1) ≤ Nat.card G → u i B ≤ v i})

variable [Finite I] [Finite G]

theorem count (m : ∀ i, StrictMono (u i)) :
    (indices I (Nat.card G)).ncard ≤ (vectors u).ncard := by
  have fin : (vectors u).Finite := (toFinite _).image _
  suffices sub : indices I (Nat.card G) ⊆ tag u '' vectors u from
    (ncard_le_ncard sub).trans (ncard_image_le fin)
  rintro ⟨S,T⟩ ⟨s,t⟩
  change S.ncard = Nat.card G ∧ T = ∅ ∨ S.ncard < Nat.card G ∧ ∃ i ∈ S, T = {i} at t
  obtain ⟨i,b,a,e⟩ : ∃ i ∈ S, S.ncard ≤ Nat.card G ∧
      (S.ncard = Nat.card G ∧ T = ∅ ∨ S.ncard < Nat.card G ∧ T = {i}) := by
    rcases t with h|⟨a,i,b,r⟩
    · obtain ⟨i,b⟩ := s
      exact ⟨i,b,h.1.le,.inl h⟩
    exact ⟨i,b,a.le,.inr ⟨a,r⟩⟩
  obtain ⟨X,x,f,l,q⟩ := peak m b a
  have eq : {j | u j ∅ < u j (X j)} = S := by
    rw [← l]
    ext j
    exact ⟨fun z ↦ by_contra fun d ↦ (show u j ∅ < u j (X j) from z).not_ge
      (by rw [absent X d]),fun z ↦ m j ⟨empty_subset _,
        fun d ↦ z.ne_empty (Subset.antisymm d (empty_subset _))⟩⟩
  refine ⟨_,⟨X,⟨x,f⟩,rfl⟩,?_⟩
  simp only [tag,eq,Prod.mk.injEq,true_and]
  rcases e with ⟨a,rfl⟩|⟨a,rfl⟩
  · simp [a]
  ext j
  refine ⟨fun z ↦ ?_,fun d ↦ by rw [mem_singleton_iff] at d; subst j; exact ⟨b,a,q⟩⟩
  change j = i
  by_contra n
  have r := rest_size m x.1 l b q z.1 n
  have y := peak_size m x.1 l z.1 z.2.2
  have p := (ncard_pos (toFinite S)).mpr s
  omega

end FairMany.Atlas
