module

public import LeanSmallProblems.FairTariffLock
import Mathlib.Tactic.Linarith

/-! Pareto rows on a common supporting plane cannot be recombined
to leave even one spare good. Arbitrarily many rows and repetitions
are allowed. Positive-price agents must retain their counts. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

lemma flat {J : Type*} [Fintype J] {f g : J → ℝ} (l : ∀ j, f j ≤ g j)
    (s : ∑ j, g j ≤ ∑ j, f j) (j : J) : f j = g j :=
  (l j).eq_or_lt.resolve_right fun b ↦
    s.not_gt (Finset.sum_lt_sum (fun i _ ↦ l i) ⟨j,Finset.mem_univ _,b⟩)

variable [Fintype I] [Finite G] {J : Type*} [Fintype J]
  {X₀ Y₀ : J → I → Set G}

theorem Price.family (c : Price u F v) (hu : ∀ j, StrictMono (u j))
    (z : ∀ r, mass u F v (X₀ r) = 1)
    (y : ∀ r, Feasible (Y₀ r)) (d : ∀ r, Meets u F (Y₀ r))
    (t : ∀ i, ∑ r, charge u F v i (Y₀ r i) ≤ ∑ r, charge u F v i (X₀ r i)) :
    (∀ r, Free (Y₀ r) = ∅ ∧ mass u F v (Y₀ r) = 1) ∧
    ∀ i, ∑ r, charge u F v i (Y₀ r i) = ∑ r, charge u F v i (X₀ r i) := by
  have a (r) := (z r).le.trans (c.bound _ (y r) (d r))
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ t i)
  have m := Finset.sum_le_sum (s := Finset.univ) (fun r _ ↦ a r)
  unfold mass at m
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := I))
    (f := fun r i ↦ charge u F v i (Y₀ r i))] at m
  refine ⟨?_,flat t m⟩
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := J))
    (f := fun i r ↦ charge u F v i (X₀ r i))] at b
  intro r
  have h := (flat a b r).symm.trans (z r)
  exact ⟨c.full hu (y r) (d r) h.le,h⟩

theorem Price.two (c : Price u F v) (hu : ∀ j, StrictMono (u j))
    (x : mass u F v X = 1) (w : mass u F v W = 1)
    (y : Feasible Y) (z : Feasible Z) (d : Meets u F Y) (g : Meets u F Z)
    (t : ∀ i, charge u F v i (Y i) + charge u F v i (Z i) ≤
      charge u F v i (X i) + charge u F v i (W i)) :
    Free Y = ∅ ∧ Free Z = ∅ ∧
      mass u F v Y = 1 ∧ mass u F v Z = 1 ∧
      ∀ i, charge u F v i (Y i) + charge u F v i (Z i) =
        charge u F v i (X i) + charge u F v i (W i) := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ t i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at a
  change mass u F v Y + mass u F v Z ≤ mass u F v X + mass u F v W at a
  have b := c.bound _ y d
  have l := c.bound _ z g
  have e : mass u F v Y = 1 := by linarith
  have f : mass u F v Z = 1 := by linarith
  refine ⟨c.full hu y d e.le,c.full hu z g f.le,e,f,flat t ?_⟩
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  change mass u F v X + mass u F v W ≤ mass u F v Y + mass u F v Z
  linarith

end FairMany.Tariff
