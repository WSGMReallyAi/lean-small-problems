module

public import LeanSmallProblems.Erdos677.Bands

/-!
# Erdős 677 的任意半宽反向中心带

用余项正性把反向递推向前跨两步估计，避免在分母引入间距。
-/

@[expose] public section
namespace Erdos677.Radius
open Finset Packets Diagonal Recurrence Overlap Reflect
open scoped Nat

theorem anti_window {m n k A B X j : ℕ} (hm : n + k < m) (hx : X = m + n + k + 1)
    (he : prodI m k * A = prodI n k * B) (hj : j < k) :
    window X j ∣ (2*j)! * (Nat.lcmUpto k * mass m n k (anti k j)) *
      (F m n k A B j).natAbs := by
  let Z := (F m n k A B j).natAbs
  let W := Nat.lcmUpto k * mass m n k (anti k j)
  have h : lcmInterval (X-j-1) (2*j+1) ∣ W * Z := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    change i ∣ W * Z
    rcases le_total X i with h₁ | h₁
    · let t := i-X
      have ht : t ≤ j := by unfold t; omega
      have hv : residual (X+t) (n+t) (k-t) ∣ Z := by
        simpa [Z,hx] using Int.natAbs_dvd_natAbs.mpr
          (Reflect.plus_dvd hm he (ht.trans hj.le) ht)
      have hw : common (X+t) (n+t) (k-t) ∣ W :=
        support (by omega) (by omega) (by omega) (by omega)
      have hh := Nat.mul_dvd_mul hw hv
      rwa [factor,show X+t=i by unfold t; omega] at hh
    · let t := X-i
      have ht : t ≤ j := by unfold t; omega
      have hv : residual (X-t) n (k-t) ∣ Z := by
        simpa [Z,hx] using Int.natAbs_dvd_natAbs.mpr
          (Reflect.minus_dvd hm he (ht.trans hj.le) ht)
      have hw : common (X-t) n (k-t) ∣ W :=
        support (b := 0) (by omega) (by omega) (by omega) (by omega)
      have hh := Nat.mul_dvd_mul hw hv
      rwa [factor,show X-t=i by unfold t; omega] at hh
  have hh := (prod_dvd_factorial_mul_lcmInterval' (Nat.succ_pos (2*j)) (X-j-1)).trans
    (Nat.mul_dvd_mul_left _ h)
  rw [Nat.succ_sub_one,show X-j-1+(2*j).succ=X+j by omega,← mul_assoc] at hh
  exact hh

/-- 从第 j 步走两步时，减项严格为正。 -/
theorem anti_error {m n k A B X j : ℕ} (hm : n + k < m) (hx : X = m + n + k + 1)
    (hab : A < B) (he : prodI m k * A = prodI n k * B) (hj : j < k) :
    (F m n k A B j).natAbs ≤ (A+B) * (k*X)^j := by
  zify
  rw [abs_of_pos (Reflect.positive hm hab he hj)]
  have hX : center m n k = X := by unfold center; omega
  have hd : 0 < (m : ℤ)-n := by omega
  induction j using Nat.twoStepInduction with
  | zero =>
    simp only [F,err,f,mul_one,pow_zero]
    rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> ring_nf <;> omega
  | one =>
    have h₀ := Reflect.positive hm hab he (by omega : 0 < k)
    have hu : (B : ℤ) + (-1 : ℤ)^k*A ≤ A+B := by
      rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> ring_nf <;> omega
    rw [show F m n k A B 1 = ((B : ℤ)+(-1 : ℤ)^k*A)*(k*(X : ℤ)) -
        ((m : ℤ)-n)*F m n k A B 0 by simp only [F,err,f,hX]; ring,pow_one]
    exact (sub_le_self _ (mul_pos hd h₀).le).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  | more j ih _ =>
    have hp := Reflect.positive hm hab he (by omega : j < k)
    have hn := Reflect.positive hm hab he (by omega : j+1 < k)
    have h₁ : 0 ≤ (k : ℤ)^2 - ((j : ℤ)+1)^2 := sub_nonneg.mpr (by gcongr; omega)
    have h₂ : 0 ≤ (X : ℤ)^2 - ((j : ℤ)+1)^2 := sub_nonneg.mpr (by gcongr; omega)
    have h₃ : 0 < (2*(j : ℤ)+3)*((m : ℤ)-n)*F m n k A B (j+1) := by positivity
    have hh : ((k : ℤ)^2 - ((j : ℤ)+1)^2) * ((X : ℤ)^2 - ((j : ℤ)+1)^2) ≤
        (k*(X : ℤ))^2 := by
      rw [mul_pow]
      exact mul_le_mul (sub_le_self _ (sq_nonneg _)) (sub_le_self _ (sq_nonneg _))
        h₂ (sq_nonneg _)
    rw [F,step,hX]
    unfold F at hp h₃ ih
    rw [hX] at hp h₃ ih
    apply (sub_le_self _ h₃.le).trans
    rw [pow_add,← mul_assoc,mul_comm _ ((k*(X : ℤ))^2)]
    exact mul_le_mul hh (ih (by omega)) hp.le (sq_nonneg _)

private lemma window_lower {X j : ℕ} (h : 2 * j < X) :
    X^(2*j+1) ≤ 2^(2*j+1) * window X j := by
  let s := Ioc (X-j-1) (X+j)
  have hs : #s = 2*j+1 := by unfold s; rw [Nat.card_Ioc]; omega
  have hh : (∏ _i ∈ s, X) ≤ ∏ i ∈ s, 2*i := by
    apply prod_le_prod
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    omega
  rwa [prod_mul_distrib,prod_const,prod_const,hs] at hh

def cost (k j : ℕ) :=
  2^(2*j+1) * (2*j)! * (Nat.lcmUpto k) * (2*Nat.lcmUpto k) * k^j

/-- 任意反向半宽，适用于单向整除。 -/
theorem anti_uniform {m n k r X j : ℕ} (hm : n + k < m) (hx : X = m + n + k + 1)
    (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) (hj : j < k) :
    X^(j+1) ≤ cost k j * mass m n k (anti k j) := by
  obtain ⟨A,B,_,hab,hb,h⟩ := small_ratio (by omega) hm.le hr he
  have hp : 0 < (F m n k A B j).natAbs := Int.natAbs_pos.mpr
    (Reflect.positive hm hab h hj).ne'
  have hu : 0 < mass m n k (anti k j) :=
    prod_pos fun _ hz ↦ packet_pos m n k (mem_filter.mp hz).1
  have hw := Nat.le_of_dvd (Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (Nat.lcmUpto_pos _) hu)) hp)
    (anti_window hm hx h hj)
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
  have hv := (anti_error hm hx hab h hj).trans
    (Nat.mul_le_mul_right _ (show A+B ≤ 2*Nat.lcmUpto k by omega))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < X) j)
  rw [← pow_add,show j+1+j=2*j+1 by omega]
  apply (window_lower (by omega : 2*j < X)).trans
  apply (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_left _ hv))).trans
  rw [mul_pow,cost]
  exact le_of_eq (by ring)

end Erdos677.Radius
