module

public import LeanSmallProblems.FairFeeSplice

/-! Count also every exempt recipient actually reached by the cut. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Finite I] [Finite G]

theorem exits (x : Feasible X) (n : Disjoint S T)
    (v : ∀ q ∈ T, ∃ l ∈ Force W X T S, (W l ∩ X q).Nonempty) :
    (Force W X T S).ncard + T.ncard ≤
      (Items W (Force W X T S) \ Items X S).ncard + S.ncard := by
  let D := Force W X T S
  have a (j) (t : j ∈ (D ∪ T) \ S) : (Link W X D j).Nonempty := by
    rcases t.1 with d|d
    · exact links n j ⟨d,t.2⟩
    obtain ⟨l,r,z,h,e⟩ := v j d
    exact ⟨z,e,l,r,h⟩
  have sub : Items (Link W X D) ((D ∪ T) \ S) ⊆ Items W D \ Items X S := by
    rintro z ⟨j,t,e,g⟩
    refine ⟨g,?_⟩
    rintro ⟨l,h,q⟩
    exact t.2 (x q e ▸ h)
  have m := (items_bound (link_ok x) a).trans (ncard_le_ncard sub)
  have b : S ⊆ D ∪ T := force_start.trans subset_union_left
  have := ncard_sdiff_add_ncard_of_subset b
  rw [ncard_union_eq (force_avoid n)] at this
  change _ + S.ncard = D.ncard + T.ncard at this
  change D.ncard + _ ≤ (Items W D \ _).ncard + _
  omega

end FairMany.Fee
