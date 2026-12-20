module

public import LeanSmallProblems.FairAccessHall

/-! Symmetric unit exchanges derived from uncrossing tight Hall inequalities. -/
@[expose] public section
namespace FairMany.Access
open Set

variable {A G : Type*} {E : A → Set G} {x y : A → ℕ} {a : A}
  {S T : Finset A} [Finite G]

def Tight (E : A → Set G) (x : A → ℕ) (S : Finset A) :=
  ∑ i ∈ S, x i = (area E S).ncard

variable [DecidableEq A]

lemma submod (E : A → Set G) (S T : Finset A) :
    (area E (S ∪ T)).ncard + (area E (S ∩ T)).ncard ≤
      (area E S).ncard + (area E T).ncard := by
  refine le_trans ?_ (ncard_union_add_ncard_inter (area E S) (area E T)).le
  refine Nat.add_le_add (ncard_le_ncard ?_) (ncard_le_ncard ?_)
  · rintro z ⟨i,m,v⟩
    exact (Finset.mem_union.mp m).imp (fun h ↦ ⟨i,h,v⟩) (fun h ↦ ⟨i,h,v⟩)
  rintro z ⟨i,m,v⟩
  exact ⟨⟨i,(Finset.mem_inter.mp m).1,v⟩,⟨i,(Finset.mem_inter.mp m).2,v⟩⟩

lemma uncross (h : Hall E x) (s : Tight E x S) (t : Tight E x T) :
    Tight E x (S ∪ T) ∧ Tight E x (S ∩ T) := by
  have := h (S ∪ T)
  have := h (S ∩ T)
  have := submod E S T
  have := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := x)
  unfold Tight at *
  constructor <;> omega

lemma cross (p : Hall E x) (q : Hall E y) (s : Tight E x S) (t : Tight E y T) :
    ∑ i ∈ S \ T, y i ≤ ∑ i ∈ S \ T, x i := by
  have := q (S ∪ T)
  have := p (S ∩ T)
  have := submod E S T
  have eq : S \ T = S \ (S ∩ T) := by ext; simp
  have e (v : A → ℕ) : ∑ i ∈ S \ T, v i + ∑ i ∈ S ∩ T, v i = ∑ i ∈ S, v i := by
    rw [eq]
    exact Finset.sum_sdiff Finset.inter_subset_left
  have := e x
  have := e y
  have := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := y)
  unfold Tight at *
  omega

omit [Finite G] [DecidableEq A] in
lemma tight_empty (E : A → Set G) (x : A → ℕ) : Tight E x ∅ := by
  have : area E ∅ = ∅ := by ext; simp [area]
  simp [Tight,this]

omit [DecidableEq A] in
/-- A new unit fits on its own, or there is a donor whose unit can
simultaneously be exchanged in both directions. -/
theorem exchange [Finite A] (p : Hall E x) (q : Hall E y) (up : x a < y a) :
    (∀ S, Tight E x S → a ∉ S) ∨
      ∃ b, y b < x b ∧ (∀ S, Tight E x S → a ∈ S → b ∈ S) ∧
        ∀ T, Tight E y T → b ∈ T → a ∈ T := by
  classical
  let := Fintype.ofFinite A
  by_cases h : ∀ S, Tight E x S → a ∉ S
  · exact .inl h
  push Not at h
  obtain ⟨R,r,ar⟩ := h
  let L := Finset.univ.filter fun S ↦ Tight E x S ∧ a ∈ S
  let M := Finset.univ.filter fun T ↦ Tight E y T ∧ a ∉ T
  obtain ⟨S,m,low⟩ := Finset.exists_min_image L Finset.card
    ⟨R,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,ar⟩⟩
  obtain ⟨T,n,high⟩ := Finset.exists_max_image M Finset.card
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tight_empty _ _,by simp⟩⟩
  obtain ⟨s,sa⟩ := (Finset.mem_filter.mp m).2
  obtain ⟨t,ta⟩ := (Finset.mem_filter.mp n).2
  have ex : ∃ b ∈ S \ T, y b < x b := by
    by_contra! no
    exact (cross p q s t).not_gt (Finset.sum_lt_sum no
      ⟨a,Finset.mem_sdiff.mpr ⟨sa,ta⟩,up⟩)
  obtain ⟨b,bt,down⟩ := ex
  obtain ⟨bs,no⟩ := Finset.mem_sdiff.mp bt
  refine .inr ⟨b,down,?_,?_⟩
  · intro U u v
    have c := low (S ∩ U) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(uncross p s u).2,Finset.mem_inter.mpr ⟨sa,v⟩⟩)
    have e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left c
    exact (Finset.mem_inter.mp (e.symm ▸ bs : b ∈ S ∩ U)).2
  intro U u v
  by_contra w
  have c := high (T ∪ U) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(uncross q t u).1,by simp [ta,w]⟩)
  have e := Finset.eq_of_subset_of_card_le Finset.subset_union_left c
  exact no (e.symm ▸ (Finset.mem_union_right T v))

end FairMany.Access
