module
public import LeanSmallProblems.CHSH.SharedModel

/-! # A binary test of pairwise commutation on the state

P and Q act on the same receiver. A copy of Q and an intersection
witness live on another receiver. Only state-dependent identities are used.
-/

@[expose] public section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Copies
open Spin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem coincide {x y : H} (hx : ⟪x, x⟫ ≤ ⟪x, y⟫) (hy : ⟪y, y⟫ ≤ ⟪x, y⟫) :
    x = y := by
  have e : ⟪x - y, x - y⟫ ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x y]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm e real_inner_self_nonneg))

/-- Transfer a zero or identity to the cyclic span by passing one more
spectator effect through an opposite copy. -/
theorem transport {w : H} {P M T : Op H} (copy : P w = M w)
    (comm : Function.Commute T M) (z : T w = 0) : T (P w) = 0 := by
  rw [copy, comm w, z, map_zero]

/-- The common vector h is the action of a binary conjunction effect.
Its square norm need only be bounded by its probability. -/
theorem intersection {P Q M : Op H} {w h : H}
    (sp : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (sq : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (sm : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫)
    (cm : Function.Commute P M)
    (cq : Function.Commute Q M) (copy : Q w = M w) (pp : P (P w) = P w) (qq : Q (Q w) = Q w)
    (ph : P h = h) (qh : Q h = h) (bound : ⟪h, h⟫ ≤ ⟪w, h⟫)
    (mass : ⟪w, h⟫ = ⟪P w, Q w⟫) : P (Q w) = h := by
  have z : ⟪P (Q w), h⟫ = ⟪w, h⟫ := by rw [sp, ph, sq, qh]
  have mm : M (M w) = M w := by
    rw [← copy, ← cq w, ← copy, qq]
  have norm : ⟪P (Q w), P (Q w)⟫ = ⟪P w, Q w⟫ := by
    rw [copy, cm w, sm, ← cm w, ← cm (M w), mm, ← sp, pp]
  exact coincide (by rw [norm, z, mass]) (by rwa [z])

/-- Apply the indicated word of effects to w. -/
def word {I : Type*} (P : I → Op H) (w : H) : List I → H
  | [] => w
  | i :: is => P i (word P w is)

lemma slide {I : Type*} {P M : I → Op H} {w : H}
    (copy : ∀ i, P i w = M i w) (comm : ∀ i j, Function.Commute (P i) (M j))
    (is : List I) (j : I) :
    word P w (is ++ [j]) = M j (word P w is) := by
  induction is with
  | nil => exact copy j
  | cons i is ih => rw [List.cons_append, word, ih, comm i j, word]

theorem cyclic {I : Type*} {P M : I → Op H} {T : Op H} {w : H}
    (copy : ∀ i, P i w = M i w) (comm : ∀ i j, Function.Commute (P i) (M j))
    (tc : ∀ j, Function.Commute T (M j)) (z : T w = 0) (is : List I) :
    T (word P w is) = 0 := by
  induction is using List.reverseRecOn with
  | nil => exact z
  | append_singleton is j ih => rw [slide copy comm, tc j, ih, map_zero]

end CHSH.Quantum.Shared.Copies
