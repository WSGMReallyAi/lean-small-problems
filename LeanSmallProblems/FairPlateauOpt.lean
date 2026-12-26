module

public import LeanSmallProblems.FairPlateauCost

/-! Minimize the largest cost and then the set of coordinates that
attain it. Pareto improvements preserve both properties. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

variable [Finite I] [Finite G] [Nonempty I]

theorem choose_opt (hu : ∀ i, StrictMono (u i)) (n : Nat.card I ≤ Nat.card G)
    (L : ℕ) (l : 0 < L) (w : I → ℕ) :
    ∃ X b, Opt u L w X b := by
  classical
  let P (b) := ∃ X, Feasible X ∧ Live u X ∧ ∀ i, cost u L w i (X i) ≤ b
  have a : ∃ b, P b := by
    obtain ⟨X,o⟩ := Retain.exists_stage (r := 0) hu (by simpa)
    obtain ⟨i,_,h⟩ := Set.Finite.exists_maximalFor (fun i ↦ cost u L w i (X i)) univ
      (by toFinite_tac) univ_nonempty
    exact ⟨cost u L w i (X i),X,o.feasible,o.live,fun j ↦ le_of_not_gt fun t ↦ t.not_ge
      (h (mem_univ j) t.le)⟩
  let b := Nat.find a
  let D := {X | Feasible X ∧ Live u X ∧ ∀ i, cost u L w i (X i) ≤ b}
  have e : D.Nonempty := Nat.find_spec a
  obtain ⟨W,⟨f,v,c⟩,m⟩ := Set.Finite.exists_minimalFor
    (fun X ↦ High u L w X b) D (by toFinite_tac) e
  obtain ⟨X,x,r,p,g⟩ := extend hu f
  have t : Live u X := fun j ↦ (v j).trans_le (g j)
  have s : ∀ j, cost u L w j (X j) ≤ b := fun j ↦ (down (g j)).trans (c j)
  have z : High u L w X b ⊆ High u L w W b :=
    (below (X := W) (Y := X) (fun j ↦ Or.inl (g j)) c).2
  refine ⟨X,b,⟨x,r⟩,p,t,s,?_,?_⟩
  · by_contra h
    have all (i) : cost u L w i (X i) < b :=
      (s i).lt_of_ne (fun o ↦ h ⟨i,o⟩)
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have := all i
    have u' : P (b-1) := ⟨X,x,t,fun j ↦ by have := all j; omega⟩
    have o : b ≤ b-1 := Nat.find_min' a u'
    omega
  intro Y y q d j k
  have u' := below d s
  have u₁ := m (j := Y) ⟨y,q,u'.1⟩ (u'.2.trans z)
  have h : cost u L w j (Y j) = b := u₁ (z k)
  by_contra! strict
  have e := step (L := L) (w := w) strict
  have := s j
  omega

omit [Finite I] [Nonempty I] in
theorem Opt.min (o : Opt u L w X b) (y : Feasible Y) (t : Live u Y)
    (h : ∀ i, cost u L w i (Y i) ≤ d) : b ≤ d := by
  by_contra! n
  obtain ⟨j,e⟩ := o.active
  have g := o.best _ y t (fun i ↦ Or.inr ((h i).trans_lt n)) j e
  exact ((h j).trans_lt n).not_ge ((show cost u L w j (X j) = b from e).ge.trans (down g))

end FairMany.Plateau
