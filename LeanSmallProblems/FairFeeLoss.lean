module

public import LeanSmallProblems.FairFeeBest

/-! Exact loss relative to any joint allocation, using a single optimal price vector. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G]

def Optimal (u : I → Set G → R) (k : ℕ) (w : G → ℕ) :=
  best u k + ∑ z, w z = ∑ j, rate u k w j

theorem optimal (hu : ∀ j, StrictMono (u j)) : ∃ w, Optimal u k w := by
  obtain ⟨w,y⟩ := Gains.attained (k := k) hu
  refine ⟨w,y.antisymm ?_⟩
  by_contra! t
  have := (Gains.iff hu (k := k) (d := best u k + 1)).mp ⟨w,by omega⟩
  omega

noncomputable def waste (u : I → Set G → R) (k : ℕ) (w : G → ℕ)
    (X : I → Set G) (j : I) := cost w (X j) - (rate u k w j + 1)

theorem Optimal.loss (o : Optimal u k w) (hu : ∀ j, StrictMono (u j))
    (x : Feasible X) (m : ∀ j, Pays (u j) k (X j)) :
    Nat.card I + best u k + (Free X).ncard + extra w (Free X) +
      ∑ j, waste u k w X j = Nat.card G := by
  have a (j) : cost w (X j) = rate u k w j + 1 + waste u k w X j := by
    have := (paid_value (benchmark_ne hu (m j)) (joint_rate u k w X x m j)).1
    unfold waste
    omega
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ a j
  have t := total w x
  unfold Optimal at o
  rw [z,Finset.sum_add_distrib,norm,← o] at t
  unfold cost at t
  omega

omit [Fintype I] in
lemma exact_rate (hu : ∀ j, StrictMono (u j)) (x : Feasible X)
    (m : ∀ j, Pays (u j) k (X j)) (e : waste u k w X i = 0) :
    Rate w (rate u k w i) (X i) := by
  have h := paid_value (benchmark_ne hu (m i)) (joint_rate u k w X x m i)
  have := h.1
  unfold waste at e
  exact h.2 (by omega)

end FairMany.Fee
