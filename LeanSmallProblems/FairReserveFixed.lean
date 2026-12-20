module

public import LeanSmallProblems.FairReserveBudget

/-! Preserve all comparisons once, before quantifying over deletion rules. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {I G R : Type*} [LinearOrder R] [Finite G]

lemma ordinal (u : Set G → R) (h : StrictMono u) :
    ∃ v : Set G → ℕ, StrictMono v ∧ v ∅ = 0 ∧ FairDivision.DR v ∧
      ∀ X Y, v X ≤ v Y ↔ u X ≤ u Y := by
  classical
  let f (X : Set G) := {B | u B ≤ u X}.ncard
  have lt {X Y} (w : u X < u Y) : f X < f Y :=
    ncard_lt_ncard ⟨fun _ t ↦ le_trans t w.le,fun s ↦ w.not_ge (s (show Y ∈
      {B | u B ≤ u Y} from le_rfl))⟩
  obtain ⟨v,m,z,d,c⟩ := FairDivision.represent (f := f) (fun _ _ t ↦ lt (h t))
  refine ⟨v,m,z,d,fun X Y ↦ (c X Y).trans ⟨fun t ↦ le_of_not_gt fun w ↦ (lt w).not_ge t,?_⟩⟩
  exact fun t ↦ ncard_le_ncard (fun _ w ↦ le_trans w t)

theorem all_rules (u : I → Set G → R) (h : ∀ i, StrictMono (u i)) :
    ∃ v : I → Set G → ℕ, (∀ a, StrictMono (v a)) ∧
      (∀ a, v a ∅ = 0) ∧ (∀ a, FairDivision.DR (v a)) ∧
      ∀ r : Rule I G, Solves r v ↔ Solves r u := by
  choose v m z d t using fun i ↦ ordinal (u i) (h i)
  refine ⟨v,m,z,d,?_⟩
  intro r
  have c (X) : contours v X = contours u X := by
    funext i; ext A; exact t i A (X i)
  simp only [Solves,Efficient,c,t]

/-- The profile is chosen once. The target budgets and observer counts
may subsequently be varied independently. -/
theorem fixed_profile [Finite I] [Nonempty I] {k : ℕ} (hk : 0 < k)
    (size : Nat.card G = Nat.card I * (4 * k + 3) + 1) :
    ∃ u : I × Bool → Set G → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      (∀ K : I × Bool → ℕ, AtLeastOne K →
        (Solves (Common fun i E ↦ E.ncard ≤ K i) u ↔ ∃ i, k < K i)) ∧
      (∀ b l : ℕ, 0 < b → (Solves (Observers b l) u ↔ k < l)) ∧
      (∀ K : I × Bool → ℕ,
        Solves (Partners fun j i E ↦ E.ncard ≤ K (j,i)) u → ∃ i, k < K i) := by
  obtain ⟨D,F,d⟩ := profile_exists size
  obtain ⟨u,m,z,r,e⟩ := all_rules (value (grades D F))
    (fun i ↦ strict ((D i.1).grade_mono (F i.1) i.2))
  exact ⟨u,m,z,r,fun _ p ↦ (e _).trans (d.budget_iff hk p),
    fun _ _ hb ↦ (e _).trans (d.uniform_iff hk hb),fun _ f ↦ d.paired ((e _).mp f)⟩

end FairMany.Reserve
