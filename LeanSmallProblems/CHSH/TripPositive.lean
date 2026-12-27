module
public import LeanSmallProblems.CHSH.TripMatched

/-! # Commuting effects have positive mixed moments without a completeness assumption -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P Q U V : Op H}

namespace Effect

theorem nonneg (A : Effect P) (v : H) : 0 ≤ ⟪v, P v⟫ :=
  le_trans real_inner_self_nonneg (A.square v)

theorem le (A : Effect P) (v : H) : ⟪v, P v⟫ ≤ ⟪v, v⟫ := by
  have h : 0 ≤ ⟪v - P v, v - P v⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, A.symm v v] at h
  linarith only [h, A.square v]

theorem decrease (A : Effect P) (B : Observable U) (h : Function.Commute P U)
    (v : H) : ⟪U v, P (U v)⟫ ≤ ⟪v, P v⟫ := by
  have step (x : H) :
      2 * ⟪U x, P (U x)⟫ ≤ ⟪x, P x⟫ + ⟪U (U x), P (U (U x))⟫ := by
    have e := A.nonneg (x - U (U x))
    simp only [map_sub, inner_sub_left, inner_sub_right] at e
    rw [real_inner_comm (P x) (U (U x)), A.symm] at e
    rw [B.symm x (P (U x)), ← h (U x)]
    linarith only [e]
  by_contra! nd
  let d := ⟪U v, P (U v)⟫ - ⟪v, P v⟫
  have hd : 0 < d := sub_pos.mpr nd
  have chain (n : ℕ) : ∃ x, ⟪x, x⟫ ≤ ⟪v, v⟫ ∧ (n:ℝ) * d ≤ ⟪x, P x⟫ ∧
      ⟪x, P x⟫ + d ≤ ⟪U x, P (U x)⟫ := by
    induction n with
    | zero =>
      exact ⟨v, le_rfl, by simpa using A.nonneg v, by dsimp [d]; linarith⟩
    | succ n ih =>
      obtain ⟨x, hx, hs, hg⟩ := ih
      exact ⟨U x, le_trans (B.bound x) hx,
        by rw [Nat.cast_succ]; linarith, by linarith only [hg, step x]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (⟪v, v⟫ / d)
  obtain ⟨x, hx, hs, -⟩ := chain n
  exact (not_lt.mpr (hs.trans ((A.le x).trans hx))) ((div_lt_iff₀ hd).mp hn)

theorem joint_nonneg (A : Effect P) (B : Effect Q) (h : Function.Commute P Q)
    (v : H) : 0 ≤ ⟪P v, Q v⟫ := by
  have obs : Observable (LinearMap.id - Q) := by
    constructor
    · intro v w
      simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
        inner_sub_right, B.symm]
    · intro x
      simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
        inner_sub_right, B.symm x x]
      linarith only [B.square x, B.nonneg x]
  have hd := A.decrease obs (fun x => by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, h x]) v
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    inner_sub_left, inner_sub_right] at hd
  rw [real_inner_comm (P v) (Q v), ← A.symm v (Q v)] at hd
  linarith only [hd, A.nonneg (Q v)]

end Effect

def error (U : Op H) : Op H :=
  (2:ℝ)⁻¹ • (LinearMap.id - U)

theorem error_apply (v : H) : error U v = (2:ℝ)⁻¹ • (v - U v) := rfl

theorem error_value (v : H) : ⟪v, error U v⟫ = (⟪v, v⟫ - ⟪v, U v⟫) / 2 := by
  rw [error_apply, real_inner_smul_right, inner_sub_right]
  ring

theorem error_effect (A : Observable U) : Effect (error U) := by
  constructor
  · intro v w
    simp only [error_apply, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, A.symm]
  · intro v
    simp only [error_apply, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, A.symm v v]
    linarith only [A.bound v]

theorem error_commute (h : Function.Commute U V) : Function.Commute (error U) (error V) := by
  intro x
  simp only [error_apply, map_smul, map_sub, h x]
  module

theorem error_product (A : Observable U) (B : Observable V) (h : Function.Commute U V)
    (v : H) : 0 ≤ ⟪error U v, error V v⟫ :=
  (error_effect A).joint_nonneg (error_effect B) (error_commute h) v

theorem error_pair (v : H) :
    ⟪error U v, error V v⟫ = (⟪v, error U v⟫ + ⟪v, error V v⟫) / 2 -
      ⟪v, v⟫ / 4 + ⟪U v, V v⟫ / 4 := by
  simp only [error_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_comm v (U v)]
  ring

end CHSH.Trip
