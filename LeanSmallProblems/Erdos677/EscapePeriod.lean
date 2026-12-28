module

public import LeanSmallProblems.Erdos677.ProbeFamily

/-!
# 每个长度都能出现的周期比及其一次大素因子

右段首项和左段起点都取 L_k 的倍数。该周期对可在任意高度以上实现。
这里只指定损耗之比，不假设最小公倍数相等。
-/

@[expose] public section
namespace Erdos677.EscapePeriod
open Period
open scoped Nat

variable {k p m n : ℕ}

def ratio (k : ℕ) := Nat.lcmUpto k / k

theorem middle (hk : 5 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p < k ∧ k < 2 * p := by
  obtain ⟨p,hp,h₁,h₂⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  refine ⟨p,hp,?_,by omega⟩
  rcases hp.eq_two_or_odd with h|h <;> omega

theorem misses (hl : p < k) (hu : k < 2 * p) : ¬p ∣ k := by
  rintro ⟨s,he⟩
  have hs : 2 ≤ s := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show s ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left p hs
  omega

theorem ratio_mul (hk : 0 < k) : k * ratio k = Nat.lcmUpto k :=
  Nat.mul_div_cancel' (Cross.upto hk le_rfl)

theorem ratio_pos (hk : 0 < k) : 0 < ratio k := by
  have h := Nat.lcmUpto_pos k
  rw [← ratio_mul hk] at h
  exact Nat.pos_of_mul_pos_left h

theorem simple (hp : p.Prime) (hl : p < k) (hu : k < 2 * p) :
    (ratio k).factorization p = 1 := by
  have hk : 0 < k := by omega
  have h := Nat.factorization_lcmUpto k hp
  rw [← ratio_mul hk,Nat.factorization_mul hk.ne' (ratio_pos hk).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (misses hl hu),zero_add] at h
  rw [h]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · simpa using hl.le
  · rw [show 1 + 1 = 2 by rfl,pow_two]
    exact hu.trans_le (Nat.mul_le_mul_right p hp.two_le)

theorem losses (hk : 0 < k) (hm : Nat.lcmUpto k ∣ m + 1) (hn : Nat.lcmUpto k ∣ n) :
    loss m k = ratio k * loss n k := by
  have hn₀ : loss n k = loss 0 k :=
    periodic (Nat.modEq_zero_iff_dvd.mpr
      ((Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)).trans hn))
  have hr := recover 0 k
  rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,
    Nat.choose_self,mul_one,← ratio_mul hk] at hr
  rw [hn₀]
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [← mul_assoc,mul_comm _ (loss 0 k),hr]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [HeightProbe.loss_first ((Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ a)).trans hm),
    Nat.factorial_succ]

theorem family (hk : 5 ≤ k) (H : ℕ) :
    ∃ p m n : ℕ, p.Prime ∧ p < k ∧ k < 2 * p ∧
      (ratio k).factorization p = 1 ∧ 1 < ratio k ∧
      H ≤ n ∧ n + k ≤ m ∧ loss m k = ratio k * loss n k := by
  obtain ⟨p,hp,hl,hu⟩ := middle hk
  have he := simple hp hl hu
  have h₁ : 1 < ratio k := by
    have h₀ := ratio_pos (show 0 < k by omega)
    by_contra! h
    rw [show ratio k = 1 by omega] at he
    simp at he
  let L := Nat.lcmUpto k
  let n := L * H
  have ha (x : ℕ) : x ≤ L * x := Nat.le_mul_of_pos_left _ (Nat.lcmUpto_pos _)
  have hb := ha (n + k + 1)
  refine ⟨p,L * (n + k + 1) - 1,n,hp,hl,hu,he,h₁,ha H,by omega,
    losses (by omega) ?_ (dvd_mul_right _ _)⟩
  rw [Nat.sub_add_cancel (show 1 ≤ L * (n + k + 1) by omega)]
  exact dvd_mul_right _ _

end Erdos677.EscapePeriod
