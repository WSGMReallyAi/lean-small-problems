module

public import LeanSmallProblems.FairLatchSelect

/-! Common intermediate thresholds for the labeled rows. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

open Tariff Scarf Plateau
variable {b₀ : I → ℕ} {s : ℕ}
  {w : I → ℝ} {p : I → Set G → ℝ}


structure Layer (u : I → Set G → R) (H X : I → Set G) (k r : ℕ)
    (S : Set I) : Prop where
  base : Meets u H X
  off : ∀ i ∉ S, X i = H i
  row : ∀ i ∈ S, ∃ W F Y, Advance u H k r S W F Y i ∧ Meets u X W
  limit : ∀ Z, Feasible Z → Meets u H Z → Improves u X Z S → (Free Z).ncard < r

variable [Finite I] [Finite G]

theorem Terms.layer (d : Terms u H k S b₀)
    (hu : ∀ j, StrictMono (u j)) (v : 0 < k)
    (t : ∀ i ∈ S, b₀ i + r ≤ k + 1) (a : Space.Room u H r)
    (l : S.ncard ≤ r) (bad : ¬ Solution u k) :
    ∃ X, Layer u H X k r S := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨L,g⟩ := exists_gt (max 1 (Fintype.card I : ℝ))
  obtain ⟨v',h⟩ := max_lt_iff.mp g
  obtain ⟨w,z,e,p⟩ := d.select hu v (power_down u v') t a l bad
  choose V F Y m c using fun i : S ↦ p i i.property
  have u' (j) : ∃ i : S, ∀ l : S, u j (V i j) ≤ u j (V l j) := by
    obtain ⟨i,_,y⟩ := Set.Finite.exists_minimalFor (fun i : S ↦ u j (V i j))
      univ (toFinite _) ⟨⟨d.live.choose,d.live.choose_spec⟩,mem_univ _⟩
    exact ⟨i,fun l ↦ le_of_not_gt fun o ↦ o.not_ge (y (mem_univ l) o.le)⟩
  choose f q using u'
  let X (j : I) := if j ∈ S then V (f j) j else H j
  refine ⟨X,fun j ↦ ?_,fun j m ↦ by simp [X,m],fun i hi ↦
    ⟨_,_,_,m ⟨i,hi⟩,fun j ↦ ?_⟩,?_⟩
  · by_cases r : j ∈ S
    · simpa [X,r] using (m (f j)).paid j
    simp [X,r]
  · by_cases r : j ∈ S
    · simpa [X,r] using q j ⟨i,hi⟩
    simpa [X,r] using (m ⟨i,hi⟩).paid j
  exact fun _ y j o ↦ group_cap v' h z e d.live
    (fun j k ↦ ⟨_,c (f j),by simp [X,k]⟩) y j o

end FairMany.Ceiling
