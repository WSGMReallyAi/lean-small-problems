module

public import LeanSmallProblems.FairFeeQuiet

/-! A common survivor for all observers outside the protected group. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Finite I] [Finite G]

theorem Shelter.best (t : Shelter u F D U W) :
    ∃ Y, Shelter u F D U Y ∧ ∀ Z, Shelter u F D U Z →
      (∀ j ∉ D, u j (Y j) ≤ u j (Z j)) → ∀ j ∉ D, u j (Z j) ≤ u j (Y j) := by
  let v (X : I → Set G) (j : ↥Dᶜ) := u j (X j)
  obtain ⟨Y,y,h⟩ := Set.Finite.exists_maximalFor v {Y | Shelter u F D U Y}
    (by toFinite_tac) ⟨W,t⟩
  exact ⟨Y,y,fun Z z g j e ↦ h (j := Z) z (fun l ↦ g l l.property) ⟨j,e⟩⟩

theorem Shelter.survivor (b : Shelter u F D U W)
    (top : ∀ Z, Shelter u F D U Z →
      (∀ j ∉ D, u j (W j) ≤ u j (Z j)) → ∀ j ∉ D, u j (Z j) ≤ u j (W j))
    (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (v : ∀ j, u j ∅ < u j (F j)) (c : ∀ j ∈ D, Enough u F j (k + 1))
    (x : Partitioned X) (m : Meets u F X) (g : ∀ j ∉ D, u j (W j) ≤ u j (X j))
    (d : i ∉ D) (a : k < (X i).ncard) (z : Disjoint (X i) U)
    (r : ∀ j ∈ D, ∀ l ∈ X j, l ∉ U → 2 ≤ (X j).ncard)
    (s : ∀ j ∉ D, j ≠ i → (X j).ncard = 1 ∧ Disjoint (X j) U) :
    ∃ l ∈ X i, ∀ j ∉ D, u j {l} ≤ u j (X j) := by
  classical
  let H j := if j ∈ D then F j else W j
  have off (j) (e : j ∉ D) : H j = W j := by simp [H,e]
  have eq (j) (e : j ∈ D) : H j = F j := by simp [H,e]
  have up : Meets u F H := by
    intro j
    by_cases e : j ∈ D
    · rw [eq j e]
    rw [off j e]; exact b.pay j
  have ok : Shelter u H D U W := by
    refine ⟨b.good,fun j ↦ ?_,b.one,b.plain⟩
    by_cases e : j ∈ D
    · rw [eq j e]; exact b.pay j
    rw [off j e]
  have cap (j) (e : j ∈ D) : Enough u H j (k + 1) := by
    intro A y f
    rw [eq j e]; exact c j e A y (f.lower up)
  have pay : Meets u H X := by
    intro j
    by_cases e : j ∈ D
    · rw [eq j e]; exact m j
    rw [off j e]; exact g j e
  obtain ⟨V,y,l,t,q⟩ := ok.end_item hu h (fun j ↦ (v j).trans_le (up j)) cap x pay d a r s
  refine ⟨l,t,fun j e ↦ le_of_not_gt fun high ↦ ?_⟩
  have ne := disjoint_left.mp z t
  have inc : u j (V j) < u j {l} := by
    apply lt_of_le_of_lt _ high
    apply le_trans _ (g j e)
    exact top V ⟨y.good,fun i ↦ (up i).trans (y.pay i),y.one,y.plain⟩
      (fun i e ↦ by rw [← off i e]; exact y.pay i) _ e
  obtain ⟨Z,b',_,v'⟩ := y.safe q ne inc
  have g' : ∀ i ∉ D, u i (W i) ≤ u i (Z i) := by
    intro i p
    rw [← off i p]; exact b'.pay i
  have o : u j (W j) ≤ u j (V j) := by rw [← off j e]; exact y.pay j
  exact (o.trans_lt v').not_ge (top Z
    ⟨b'.good,fun i ↦ (up i).trans (b'.pay i),b'.one,b'.plain⟩ g' j e)

end FairMany.Fee
