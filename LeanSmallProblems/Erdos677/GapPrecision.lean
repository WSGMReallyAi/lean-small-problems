module

public import LeanSmallProblems.Erdos677.GapCarrier
public import LeanSmallProblems.Erdos677.GapExpansion

/-!
# 整表与间距平方精度

构造的两个方向同时满足全部平方条件，最小公倍数也模间距平方相同。
-/

@[expose] public section
namespace Erdos677.GapPrecision
open Finset Period QuotientSquare GapWindow GapCarrier GapExpansion
open scoped Nat

variable {k u x d N H i A B : ℕ} {q : ℕ → ℕ}

lemma units (h : Profile k u N H x d q) (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hA : A = coef x (x + d) k) (hB : B = coef (x + d) x k) (hk : 0 < k) :
    A < B ∧ d.Coprime (A * B) ∧ d.Coprime (weight x d k) := by
  have hr : (u + 1 + k) * A = (u + 1) * B := by
    rw [hA, hB]
    simpa only [coef, h.first, h.second] using SymbolOverlap.ends he
  have ha : 0 < A := hA ▸ coef_pos _ _ _
  have hab : A < B := by
    apply Nat.lt_of_mul_lt_mul_left (a := u + 1)
    rw [← hr]
    exact Nat.mul_lt_mul_of_pos_right (by omega) ha
  have ht (n : ℕ) (hn : n ≤ k) : d.Coprime n ! := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ]
      exact (h.unit _ (by omega) (by omega)).mul_right (ih (by omega))
  have hf (y : ℕ) := Nat.Coprime.of_dvd_right (Alignment.Sieve.loss_dvd_factorial y k) (ht k le_rfl)
  have h₁ : d.Coprime A := by
    rw [hA]
    exact Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (hf x)
  have h₂ : d.Coprime B := by
    rw [hB]
    exact Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (hf (x + d))
  have hh : k * A = (u + 1) * (B - A) := by
    rw [Nat.mul_sub, ← hr, add_mul (u + 1), Nat.add_sub_cancel_left]
  have hc := Nat.Coprime.of_dvd_right (show B - A ∣ k * A by rw [hh]; exact dvd_mul_left _ _)
    ((h.unit k hk (by omega)).mul_right h₁)
  refine ⟨hab, h₁.mul_right h₂, ?_⟩
  unfold weight
  rw [← hA, ← hB]
  exact (hc.pow_right _).mul_right (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left _ _) (hf x))

theorem joint (h : Profile k u N H x d q) (hu : u + 1 ≤ k)
    (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hx : (u + 1) * d < x + 1) (hy : x + k < (u + 1 + k) * d) :
    let A := coef x (x + d) k
    let B := coef (x + d) x k
    A * B * d ^ 2 ∣ total x d k A B ∧
      lcmInterval (x + d) k ≡ lcmInterval x k [MOD d ^ 2] := by
  let A := coef x (x + d) k
  let B := coef (x + d) x k
  have hk : 0 < k := by omega
  have hp : A * (x + 1 + d) ≤ B * (x + 1) := by
    have ht := (squares h hu he hx hy hk).1
    change 0 < B * (x + 1) - A * (x + 1 + d) at ht
    omega
  obtain ⟨hab, ha, hw⟩ := units h he (rfl : A = _) (rfl : B = _) hk
  have h₁ : d ^ 2 ∣ total x d k A B := by
    conv_lhs => rw [← h.split, ← prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi =>
      (squares h hu he hx hy (mem_range.mp hi)).2.2
  have h₂ : A * B ∣ total x d k A B := by
    obtain ⟨T, ht⟩ := balance hk rfl rfl hab hp
    apply (Nat.dvd_add_left (dvd_mul_right (A * B) (weight x d k * lcmInterval (x + d) k))).mp
    rw [ht]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have ht := (ha.symm.pow_right 2).mul_dvd_of_dvd_of_dvd h₂ h₁
  exact ⟨ht, Nat.ModEq.cancel_left_of_coprime (hw.pow_left 2).gcd_eq_one
    ((precision hk rfl rfl hab hp).mp ht)⟩

end Erdos677.GapPrecision
