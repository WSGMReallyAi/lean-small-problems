module

public import LeanSmallProblems.FairFeeShape

/-! Priority keeps the actual utilities of the least charged agents and the floor for the others. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

open Classical in
noncomputable def obj (u : I → Set G → R) (F : I → Set G) (p : I → ℕ) (j : I) (B : Set G) :=
  if j ∈ Cheapest p then u j B else min (u j B) (u j (F j))

lemma same (s : j ∈ Cheapest p) : obj u F p j A = u j A := by simp [obj,s]

lemma step (g : u j A ≤ u j B) : obj u F p j A ≤ obj u F p j B := by
  by_cases s : j ∈ Cheapest p
  · simpa [obj,s] using g
  simp only [obj,ite_eq_right s]
  exact min_le_min g le_rfl

lemma floor (g : u j (F j) ≤ u j A) (e : obj u F p j A ≤ obj u F p j B) :
    u j (F j) ≤ u j B := by
  by_cases s : j ∈ Cheapest p
  · rw [same s,same s] at e; exact g.trans e
  simpa [obj,s,min_eq_right g] using e

lemma above (v : Meets u F W) (g : Meets (obj u F p) W X) : Meets u F X :=
  fun j ↦ floor (v j) (g j)

lemma rise (g : Meets (obj u F p) W X) (s : j ∈ Cheapest p) (d : u j (X j) < u j A) :
    obj u F p j (W j) < obj u F p j A :=
  (g j).trans_lt (by rw [same s,same s]; exact d)

variable [Fintype I] [Fintype G] [Nonempty I]

theorem Rule.next (r : Rule u F p w k) (hu : ∀ j, StrictMono (u j))
    (n : ¬ Solution u k) (a : Feasible W) (v : Meets u F W) :
    ∃ X i, Row u F X p w k i ∧ Meets (obj u F p) W X ∧
      Nat.card G + ∑ z, w z = Nat.card I + ∑ j, p j + k := by
  classical
  let H j := if j ∈ Cheapest p then W j else F j
  have t : Meets u F H := by
    intro j
    by_cases h : j ∈ Cheapest p
    · simpa [H,h] using v j
    simp [H,h]
  have l : Meets u H W := by
    intro j
    by_cases h : j ∈ Cheapest p
    · simp [H,h]
    simpa [H,h] using v j
  obtain ⟨X,x⟩ := Front.panel hu ⟨W,a,l⟩ (Cheapest p)
  have m : Meets u F X := fun j ↦ (t j).trans (x.base j)
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ UniformEF k u X from fun e ↦ n ⟨X,x.part,x.po,e⟩)
  have s := r.inside hu x t (fun j d ↦ by simp [H,d]) f
  obtain ⟨y,z⟩ := r.shape hu x.part m f s
  refine ⟨X,i,y,fun j ↦ ?_,z⟩
  by_cases d : j ∈ Cheapest p
  · simpa [obj,H,d] using x.base j
  simp [obj,d,min_eq_right (m j)]

end FairMany.Fee
