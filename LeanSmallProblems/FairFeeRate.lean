module

public import LeanSmallProblems.FairFeeSum

/-! The ordinary sizes and marked singleton payments may now differ across agents. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype G]

/-- At equality every used mark occupies a singleton. -/
structure Rate (w : G → ℕ) (r : ℕ) (A : Set G) : Prop where
  eq : cost w A = r + 1
  single : ∀ z ∈ marked w, z ∈ A → A = {z}

lemma Rate.plain (t : Rate w r A) (d : Disjoint A (marked w)) : A.ncard = r + 1 :=
  (Fee.plain d).symm.trans t.eq

lemma Rate.mark (t : Rate w r A) (d : A = {a}) : w a = r := by
  have := t.eq
  rw [d,one] at this
  omega

lemma Rate.small (t : Rate w r A) (p : 0 < r) (d : A.ncard = 1) :
    ∃ z ∈ marked w, A = {z} := by
  obtain ⟨z,e⟩ := ncard_eq_one.mp d
  exact ⟨z,show 0 < w z by rw [t.mark e]; exact p,e⟩

lemma clean (d : Disjoint A (marked w)) (h : A.ncard = r + 1) : Rate w r A :=
  ⟨(plain d).trans h,fun _ z a ↦ (disjoint_left.mp d a z).elim⟩

/-- Each small bundle meets a mark at least as expensive as the agent's charge. -/
def Tags (u : I → Set G → R) (p : I → ℕ) (w : G → ℕ) (k : ℕ) :=
  ∀ i, ∀ A, Pays (u i) k A → A.ncard ≤ p i → ∃ z ∈ A, p i ≤ w z

def Pay (w : G → ℕ) (r : ℕ) (A : Set G) :=
  r + 1 ≤ cost w A ∧ (cost w A = r + 1 → Rate w r A)

lemma Tags.pay (c : Tags u p w k) (hu : ∀ j, StrictMono (u j)) (g : Pays (u i) k A) :
    Pay w (p i) A := by
  by_cases h : A.ncard ≤ p i
  · obtain ⟨z,o,d⟩ := c i A g h
    have := item (w := w) o
    have := (ncard_pos (by toFinite_tac)).mpr (benchmark_ne hu g)
    refine ⟨by unfold cost; omega,fun e ↦ ⟨e,?_⟩⟩
    unfold cost at e
    obtain ⟨a,rfl⟩ := ncard_eq_one.mp (show A.ncard = 1 by omega)
    rintro j _ (rfl : j = a)
    rfl
  refine ⟨by unfold cost; omega,fun e ↦ ?_⟩
  have l : cost w A ≤ A.ncard := by omega
  exact clean (unmarked l) (by unfold cost at e; omega)

end FairMany.Fee
