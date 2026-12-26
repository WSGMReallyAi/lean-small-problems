module

public import LeanSmallProblems.FairBlockSplit

/-! Reversing the two sides of the cut leaves only singletons
outside the owners. Any internal assignment of goods from the two
blocks can now be used by a prescribed group containing the owners. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

open Swap
variable {e f s : ℕ} {p : I}

theorem Divide.group (c : Divide W X i j D) (w : Feasible W) (x : Feasible X)
    (p : i ∈ T) (q : j ∈ T) (l : Internal P T) (a : Items P T ⊆ X i ∪ W j) :
    ∃ Y, Plan X W P T (D \ T) Y ∧ ∀ r ∉ T, (Y r).ncard = 1 := by
  have o : ∀ ⦃r⦄, r ∈ ((D \ T) ∪ T)ᶜ → r ∈ Dᶜ ∧ r ∉ T :=
    fun _ h ↦ ⟨fun d ↦ h (Or.inl ⟨d,fun t ↦ h (Or.inr t)⟩),fun t ↦ h (Or.inr t)⟩
  have z := disjoint_left.mp (c.separate w)
  have u : Split X W P T (D \ T) := by
    refine ⟨disjoint_sdiff_left,l,disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · rintro b g ⟨r,d,e⟩
      rcases a g with t|t
      · exact d.2 (x t e ▸ p)
      exact z ⟨r,d.1,e⟩ ⟨j,c.right,t⟩
    · rintro b g ⟨r,d,e⟩
      rcases a g with t|t
      · exact z ⟨i,c.left,t⟩ ⟨r,(o d).1,e⟩
      exact (o d).2 (w t e ▸ q)
    rintro b ⟨r,d,g⟩ ⟨l,m,t⟩
    exact z ⟨r,d.1,g⟩ ⟨l,(o m).1,t⟩
  obtain ⟨Y,y⟩ := u.plan x w
  refine ⟨Y,y,fun r h ↦ ?_⟩
  by_cases d : r ∈ D
  · rw [y.2.2.1 _ ⟨d,h⟩]
    exact c.basic _ d (fun a ↦ h (a.symm ▸ p))
  rw [y.2.2.2 _ (fun a ↦ a.elim (fun t ↦ d t.1) h)]
  exact c.other _ d (fun a ↦ h (a.symm ▸ q))

variable [Finite I] [Finite G]

lemma Plan_count (y : Plan X W P T E Y) (a : ∀ r ∉ T, (Y r).ncard = 1) :
    (Free Y).ncard + (Items P T).ncard + Nat.card I = Nat.card G + T.ncard := by
  have u := Domain.stock_count y.1 T
  rw [items_agree y.2.1,items_exact y.1 Tᶜ 1 a,mul_one] at u
  have := ncard_add_ncard_compl T
  omega

theorem Divide.bound (c : Divide W X i j D) (x : Lock u F X q) (w : Lock u F W p)
    (hu : ∀ r, StrictMono (u r)) (b : i ∈ T) (g : j ∈ T)
    (l : Internal P T) (a : Items P T ⊆ X i ∪ W j)
    (d : ∀ r ∈ T, u r (F r) < u r (P r)) :
    2 * (Nat.card G + T.ncard) ≤
      2 * ((Items P T).ncard + Nat.card I) + (Changes u F W X \ T).ncard ∧
    2 * Nat.card G + 3 * T.ncard ≤ 2 * (Items P T).ncard + 3 * Nat.card I := by
  obtain ⟨Y,y,e⟩ := c.group w.part.1 x.part.1 b g l a
  have := Plan_count y e
  have := (w.both x hu y disjoint_sdiff_left d).1
  have := (w.pair x hu y disjoint_sdiff_left d).1
  constructor <;> omega

end FairMany.Plateau
