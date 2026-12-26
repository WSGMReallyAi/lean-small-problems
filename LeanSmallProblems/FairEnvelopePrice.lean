module

public import LeanSmallProblems.FairEnvelopeFinish
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! A finite ordinal potential. One strict gain outweighs the loss
of a single donor who still finishes above the original recipient. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite G]
  {u : I → Set G → R} {X : I → Set G}

def stable (u : I → Set G → R) (X : I → Set G) :=
  ∀ i j, i ≠ j → ∀ D ⊆ X j, u i (X i) < u i (X i ∪ D) →
    u j (X j \ D) ≤ u i (X i)

section
variable [Fintype I]

noncomputable def price (u : I → Set G → R) (r : R) : ℕ :=
  3 ^ {z : I × Set G | r < u z.1 z.2}.ncard

noncomputable def cost (u : I → Set G → R) (X : I → Set G) :=
  ∑ i, price u (u i (X i))

omit [Fintype I] in
lemma cheaper [Finite I] {i : I} {B : Set G} {r : R} (h : r < u i B) :
    2 * price u (u i B) < price u r := by
  let S (r : R) := {z : I × Set G | r < u z.1 z.2}
  have p : S (u i B) ⊂ S r := by
    refine ⟨fun _ b ↦ h.trans b,fun f ↦ ?_⟩
    exact (lt_irrefl (u i B)) (f (show (i,B) ∈ S r from h))
  have d : (S (u i B)).ncard + 1 ≤ (S r).ncard := ncard_lt_ncard p (toFinite _)
  have t := Nat.pow_le_pow_right (by decide : 0 < 3) d
  rw [pow_succ] at t
  change 2 * 3 ^ (S (u i B)).ncard < 3 ^ (S r).ncard
  have : 0 < 3 ^ (S (u i B)).ncard := by positivity
  omega

variable (opt : ∀ W, Feasible W → cost u X ≤ cost u W)
include opt

theorem optimum_po : Efficient u X := by
  intro W w h i
  by_contra! strict
  have f (j) (_ : j ∈ (Finset.univ : Finset I)) :
      price u (u j (W j)) ≤ price u (u j (X j)) := by
    rcases (h j).eq_or_lt with e|s
    · rw [e]
    have := cheaper s
    omega
  have b := cheaper strict
  exact (opt W w).not_gt (Finset.sum_lt_sum f ⟨i,Finset.mem_univ _,by omega⟩)

theorem optimum_stable (x : Feasible X) : stable u X := by
  classical
  intro i j ne D sub gain
  by_contra! stay
  let W a := if a = i then X i ∪ D else if a = j then X j \ D else X a
  have w : Feasible W := by
    intro a b g p q
    have d : g ∈ D → g ∈ X j := fun z ↦ sub z
    unfold W at p q
    split_ifs at p q <;> grind [Feasible]
  have wi : W i = X i ∪ D := by simp [W]
  have wj : W j = X j \ D := by simp [W,ne.symm]
  let S := (Finset.univ : Finset I).erase i
  have eq (Z : I → Set G) : cost u Z = price u (u i (Z i)) +
      (price u (u j (Z j)) + ∑ a ∈ S.erase j, price u (u a (Z a))) := by
    unfold cost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase S _ (by simp [S,ne.symm] : j ∈ S)]
  have same : (∑ a ∈ S.erase j, price u (u a (W a))) =
      ∑ a ∈ S.erase j, price u (u a (X a)) := by
    apply Finset.sum_congr rfl
    intro a h
    simp only [S,Finset.mem_erase] at h
    simp [W,h.1,h.2.1]
  have v := opt W w
  rw [eq,eq,same,wi,wj] at v
  have := cheaper gain
  have := cheaper stay
  omega

end

theorem start [Finite I] :
    ∃ X, Feasible X ∧ Efficient u X ∧ stable u X := by
  let := Fintype.ofFinite I
  obtain ⟨X,x,best⟩ := Set.Finite.exists_minimalFor (cost u) {X | Feasible X}
    (toFinite _) ⟨fun _ ↦ ∅,by simp [Feasible]⟩
  have opt (W) (h : Feasible W) := le_of_not_gt fun e : cost u W < cost u X ↦
    e.not_ge (best (j := W) h e.le)
  exact ⟨X,x,optimum_po opt,optimum_stable opt x⟩

end FairMany.Envelope
