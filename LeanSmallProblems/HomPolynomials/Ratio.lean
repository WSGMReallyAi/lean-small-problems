module
public import LeanSmallProblems.HomPolynomials.Pivot
import Mathlib.Tactic.Linarith

/-! # Equal-weight power sums cannot mimic unequal activity ratios. -/
@[expose] public section
noncomputable section
namespace HomRatio
open Finset Matrix
variable {K : Type*} [Field K] [CharZero K] {q : ℕ}

open Classical in
omit [CharZero K] in
/-- Test all nonzero values at once. The constant moment is not needed. -/
theorem weighted {S : Type*} [Fintype S] (x : S → K) (w : S → K)
    (van : ∀ i : ℕ, i < Fintype.card S → ∑ j, w j * x j ^ (i + 1) = 0)
    (a : K) (nz : a ≠ 0) : ∑ j with x j = a, w j = 0 := by
  classical
  let t := univ.image x
  by_cases ha : a ∈ t
  · let e := (Fintype.equivFin (↥t)).symm
    let f := fun j => (e j).val
    let u := fun j => (∑ k with x k = f j, w k) * f j
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    have hu : u = 0 := by
      apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
      intro i
      have hi : i.val < Fintype.card S := by
        have h : Fintype.card (↥t) ≤ Fintype.card S := by
          rw [Fintype.card_coe]
          exact card_image_le
        exact i.isLt.trans_le h
      let g := fun b => (∑ k with x k = b, w k * x k ^ (i.val + 1))
      calc
        _ = ∑ j, g (e j).val := by
          refine sum_congr rfl fun j _ => ?_
          change ((∑ k with x k = f j, w k) * f j) * f j ^ i.val = g (f j)
          unfold g
          rw [sum_mul,sum_mul]
          refine sum_congr rfl fun k hk => ?_
          rw [(mem_filter.mp hk).2,pow_succ',mul_assoc]
        _ = ∑ b : ↥t, g b.val := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = ∑ b ∈ t, g b := sum_attach t g
        _ = 0 := by
          unfold g
          rw [sum_fiberwise_of_maps_to (g := x) (t := t)
            (fun j hj => mem_image_of_mem x hj),van _ hi]
    obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
    have eq : f j = a := congrArg Subtype.val hj
    have h := congrFun hu j
    change (∑ k with x k = f j, w k) * f j = 0 at h
    rw [eq] at h
    exact (mul_eq_zero.mp h).resolve_right nz
  · have h : ∀ j, x j ≠ a := fun j eq => ha (mem_image.mpr ⟨j,mem_univ _,eq⟩)
    simp [h]

theorem ratio (x y : Fin q → K)
    (van : ∀ d : ℕ, 1 ≤ d → d ≤ 2 * q →
      ∑ j, x j ^ d = ((q : K) + 1) * ∑ j, y j ^ d) :
    x = 0 ∧ y = 0 := by
  classical
  let f := Sum.elim x y
  let w := Sum.elim (fun _ : Fin q => (1 : K)) (fun _ : Fin q => -((q : K) + 1))
  have h : ∀ i : ℕ, i < Fintype.card (Fin q ⊕ Fin q) → ∑ j, w j * f j ^ (i+1) = 0 := by
    intro i hi
    simp only [Fintype.card_sum,Fintype.card_fin] at hi
    rw [Fintype.sum_sum_type]
    simp only [f,w,Sum.elim_inl,Sum.elim_inr,one_mul,neg_mul,sum_neg_distrib,← mul_sum]
    rw [van (i+1) (by omega) (by omega),add_neg_cancel]
  have hh (a : K) (na : a ≠ 0) :
      (univ.filter fun i => x i = a).card = 0 ∧
      (univ.filter fun i => y i = a).card = 0 := by
    have b := weighted f w h a na
    rw [sum_filter,Fintype.sum_sum_type] at b
    have u : (∑ i with x i = a, (1:K)) + (∑ i with y i = a, -((q:K)+1)) = 0 := by
      refine Eq.trans ?_ b
      rw [sum_filter,sum_filter]
      apply congrArg₂ (· + ·)
      · refine sum_congr rfl fun i _ => ?_
        by_cases he : x i = a <;> simp [f,w,he]
      · refine sum_congr rfl fun i _ => ?_
        by_cases he : y i = a <;> simp [f,w,he]
    clear b
    simp only [sum_const,nsmul_eq_mul,
      mul_one,mul_neg,← sub_eq_add_neg,sub_eq_zero] at u
    let m := (univ.filter fun i => x i = a).card
    let n := (univ.filter fun i => y i = a).card
    have e : m = n * (q + 1) := by unfold m n; exact_mod_cast u
    have u : m ≤ q := by simpa using card_le_univ (univ.filter fun i => x i = a)
    by_cases hn : n = 0
    · exact ⟨by rw [show (univ.filter fun i => x i = a).card = m from rfl,e,hn,zero_mul],hn⟩
    · have := Nat.le_mul_of_pos_left (q+1) (Nat.pos_of_ne_zero hn)
      omega
  constructor
  · funext i
    by_contra ne
    apply (Nat.not_lt_of_ge (Nat.le_of_eq (hh (x i) ne).1))
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩
  · funext i
    by_contra ne
    apply (Nat.not_lt_of_ge (Nat.le_of_eq (hh (y i) ne).2))
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩

end HomRatio
