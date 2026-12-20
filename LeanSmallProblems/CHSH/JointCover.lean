module

public import LeanSmallProblems.CHSH.JointTV
public import Mathlib.Analysis.MeanInequalities

/-! # Overlap with a flat law via a family of projections

The support is X. Projection densities need only be subnormalized on X.
-/

@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Joint
variable {X I : Type*} [Fintype X] [Fintype I] [Nonempty I]

private lemma avg_power (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ (∑ i, (Fintype.card I : ℝ)⁻¹ * z i) ^ Fintype.card I := by
  have ht : (∑ _ : I, (Fintype.card I : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have b := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : I => (Fintype.card I : ℝ)⁻¹) z (fun _ _ => by positivity) ht (fun i _ => hz i)
  apply le_trans _ (pow_le_pow_left₀ (prod_nonneg fun i _ =>
    Real.rpow_nonneg (hz i) _) b (Fintype.card I))
  rw [← prod_pow]
  apply le_of_eq
  exact prod_congr rfl fun i _ =>
    (Real.rpow_inv_natCast_pow (hz i) Fintype.card_pos.ne').symm

/-- d-fold cover by projections injective on the support. The third assumption
encodes the multiplicities. r is the claimed upper bound on overlap. -/
theorem cover_bound (q : X → ℝ) (f : I → X → ℝ) {a r : ℝ} {d : ℕ}
    (hq : ∀ x, 0 ≤ q x) (hf : ∀ i x, 0 ≤ f i x) (mass : ∀ i, ∑ x, f i x ≤ 1)
    (cover : ∀ x, ∏ i, f i x = q x ^ d) (hd : d ≤ Fintype.card I)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (root : r ^ Fintype.card I = a ^ (Fintype.card I - d)) :
    ∑ x, min a (q x) ≤ r := by
  let w := (Fintype.card I : ℝ)⁻¹
  have hw : 0 ≤ w := by unfold w; positivity
  have step (x : X) : min a (q x) ≤ r * ∑ i, w * f i x := by
    have av := avg_power (fun i => f i x) (fun i => hf i x)
    have h : 0 ≤ min a (q x) := le_min ha (hq x)
    have h' : 0 ≤ r * ∑ i, w * f i x :=
      mul_nonneg hr (sum_nonneg fun i _ => mul_nonneg hw (hf i x))
    by_contra! fail
    have bad := pow_lt_pow_left₀ fail h' (Fintype.card_pos (α := I)).ne'
    apply (not_le.mpr bad)
    calc
      min a (q x) ^ Fintype.card I =
          min a (q x) ^ (Fintype.card I - d) * min a (q x) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      _ ≤ a ^ (Fintype.card I - d) * q x ^ d :=
        mul_le_mul (pow_le_pow_left₀ h (min_le_left _ _) _)
          (pow_le_pow_left₀ h (min_le_right _ _) _) (pow_nonneg h _) (pow_nonneg ha _)
      _ ≤ _ := by
        rw [mul_pow, root, ← cover x]
        exact mul_le_mul_of_nonneg_left av (pow_nonneg ha _)
  apply (sum_le_sum (s := univ) fun x _ => step x).trans
  rw [← mul_sum, sum_comm]
  apply mul_le_of_le_one_right hr
  calc
    _ ≤ ∑ _ : I, w := sum_le_sum fun i _ => by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hw (mass i)
    _ = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)

/-- Column i contributes probability z i x. Deleting any one column must
give a subprobability on X, as happens for independent even-parity blocks. -/
theorem deletion_bound [DecidableEq I] (z : I → X → ℝ) {r : ℝ}
    (hz : ∀ i x, 0 ≤ z i x) (mass : ∀ i, ∑ x, ∏ j ∈ univ.erase i, z j x ≤ 1)
    (hr : 0 ≤ r) :
    ∑ x, min (r ^ Fintype.card I) (∏ i, z i x) ≤ r := by
  have h : 1 ≤ Fintype.card I := Fintype.card_pos
  apply cover_bound (fun x => ∏ i, z i x) (fun i x => ∏ j ∈ univ.erase i, z j x)
    (d := Fintype.card I - 1) (fun x => prod_nonneg fun i _ => hz i x)
    (fun i x => prod_nonneg fun j _ => hz j x) mass _ (by omega) (pow_nonneg hr _) hr
  · rw [show Fintype.card I - (Fintype.card I - 1) = 1 by omega, pow_one]
  intro x
  rw [show (∏ i, ∏ j ∈ univ.erase i, z j x) =
      ∏ i, ∏ j, if j = i then (1 : ℝ) else z j x from by
        apply prod_congr rfl
        intro i hi
        rw [← prod_erase_mul _ _ hi, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
        apply prod_congr rfl
        intro j hj
        simp [(mem_erase.mp hj).1]]
  rw [prod_comm, ← prod_pow]
  apply prod_congr rfl
  intro j hj
  rw [← prod_erase_mul _ _ hj, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
  calc
    _ = ∏ _ ∈ univ.erase j, z j x := prod_congr rfl fun i hi => by
      simp [(mem_erase.mp hi).1.symm]
    _ = _ := by rw [prod_const, card_erase_of_mem hj, card_univ]

end CHSH.Quantum.Joint
