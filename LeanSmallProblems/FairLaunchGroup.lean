module

public import LeanSmallProblems.FairLaunchFamily

/-! Work above an arbitrary, previously fixed recoverable floor.
Scoring only a prescribed group removes the dependence on the total
population. Outside agents are still paid their floors. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

def BestWith (u : I → Set G → R) (H : I → Set G) (p : I → Set G → ℝ)
    (w : I → ℝ) (r : ℕ) (W : I → Set G) :=
  ∀ Y, Feasible Y → Meets u H Y → r ≤ (Free Y).ncard → score p w W ≤ score p w Y

structure Rise (u : I → Set G → R) (H : I → Set G) (K : I → ℕ) (S : Set I)
    (r : ℕ) (W X : I → Set G) (i : I) : Prop where
  feasible : Feasible W
  base : Meets u H W
  room : r ≤ (Free W).ncard
  part : Partitioned X
  po : Efficient u X
  meet : Meets u W X
  up : Improves u W X S
  fail : Fails u X (K i) (X i)

omit [Fintype I] in
lemma Rise.high (a : Rise u H K S r W X i) : Meets u H X :=
  fun j ↦ (a.base j).trans (a.meet j)

lemma bestWith_closed (u : I → Set G → R) (H : I → Set G)
    (p : I → Set G → ℝ) (r : ℕ) (W : I → Set G) :
    IsClosed {w | BestWith u H p w r W} := by
  unfold BestWith
  refine every_closed fun Y ↦ ?_
  apply when_closed
  apply when_closed
  apply when_closed
  exact isClosed_le (continuous_score _ _) (continuous_score _ _)

theorem Rise.active (a : Rise u H K S r W X i) (h : RecoverAt u K r₀ H)
    (t : r ≤ r₀ i) (c : ScaleDown u p) (z : ∀ i, 0 ≤ w i)
    (d : (Active w).Nonempty) (s : Active w ⊆ S) (b : BestWith u H p w r W) :
    i ∈ Active w := by
  by_contra o
  have l : w i = 0 := le_antisymm (le_of_not_gt o) (z _)
  obtain ⟨Y,⟨y,f,e⟩,k⟩ := h X a.part a.po a.high i a.fail
  have m : Meets u H Y := by
    intro j
    by_cases n : j = i
    · rwa [n]
    exact (a.high j).trans (e j n)
  obtain ⟨j,v⟩ := d
  have n : j ≠ i := fun r ↦ o (r ▸ v)
  apply (b Y y m (t.trans f)).not_gt
  refine Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left
    (c.step _ _ _ ((a.up _ (s v)).trans_le (e _ n))) (show 0 < w j from v)⟩
  intro i' _
  by_cases q : i' = i
  · simp [q,l]
  exact mul_le_mul_of_nonneg_left (c.weak _ _ _ ((a.meet _).trans (e _ q))) (z _)

end FairMany.Tariff
