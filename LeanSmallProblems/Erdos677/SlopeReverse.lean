module

public import LeanSmallProblems.Erdos677.SlopeMask

/-!
# 整个单向检验首次失败也可以晚至二次量级

本模块特意令 y 是早起点，x 是晚起点。大小条件只在早段成立，
不得在原问题中调换强弱两个方向。
-/

@[expose] public section
namespace Erdos677.SlopeReverse
open Finset SlopeCode SlopeMeet Alignment.Sieve
open scoped Nat

variable {x y k p b N : ℕ}

lemma crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : n.Coprime m)
    (a b T : ℕ) : ∃ z, T < z ∧ z ≡ a [MOD n] ∧ z ≡ b [MOD m] := by
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hc a b
  let t := n * m * (T + 1)
  have ht : T + 1 ≤ t := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hm)
  have he : x + t ≡ x [MOD n * m] := by
    simp [t]
  exact ⟨_,show T < x + t by omega,(he.of_dvd (dvd_mul_right _ _)).trans hx,
    (he.of_dvd (dvd_mul_left _ _)).trans hy⟩

lemma transfer (h : x ≡ y [MOD N]) (hd : N ∣ lcmInterval y k) : N ∣ lcmInterval x k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases he₀ : e = 0
  · simp [he₀]
  obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
    (Nat.pos_of_ne_zero he₀) (he.trans hd)
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
  have hg := h.add_right (j - y)
  rw [Nat.add_sub_of_le h₁.le] at hg
  exact ((hg.dvd_iff he).mpr hj').trans (dvd_lcmInterval (by omega) (by omega))

lemma lowCost (hk : 21 ≤ k) : k ^ 3 ≤ Nat.lcmUpto k := by
  apply le_trans _ (Chebyshev.two_pow_le_lcmUpto (by omega))
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ' 2 n]
    apply le_trans _ (Nat.mul_le_mul_left 2 ih)
    nlinarith [Nat.pow_le_pow_left (show 5 * (n + 1) ≤ 6 * n by omega) 3,
      Nat.zero_le (n ^ 3)]

lemma size (hk : 21 ≤ k) (hp : p ≤ k ^ 2) (hy : Nat.lcmUpto k ∣ y)
    (hM : lcmInterval y k = p * N) (hN : N ∣ lcmInterval x k) :
    prodI y k ≤ (k - 1)! * common x y k := by
  have hl := Period.periodic
    (Nat.modEq_zero_iff_dvd.mpr ((Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)).trans hy))
  have hh : Period.loss 0 k * Nat.lcmUpto k = (k - 1)! * k := by
    rw [← lcmInterval_zero_eq_lcmUpto,Period.recover,prodI_eq_factorial_mul_choose,
      zero_add,Nat.choose_self,mul_one,mul_comm _ k,Nat.mul_factorial_pred (by omega)]
  have h₁ : p * k ≤ Nat.lcmUpto k :=
    (Nat.mul_le_mul_right k hp).trans (by rw [← pow_succ]; exact lowCost hk)
  have h₂ : Period.loss 0 k * p ≤ (k - 1)! := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
    rw [← hh,mul_assoc]
    exact Nat.mul_le_mul_left _ h₁
  have h₃ : N ∣ common x y k := Nat.dvd_gcd hN (by rw [hM]; exact dvd_mul_left _ _)
  rw [← Period.recover,hl,hM,← mul_assoc]
  exact Nat.mul_le_mul h₂ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos x k)) h₃)

/-- 指定一个允许隐藏的素数，独立地把它做成唯一缺失素数。 -/
theorem isolated (hk : 21 ≤ k) (hp : p.Prime) (hl : k + 1 < p)
    (hu : p ≤ b * (2 * b + 1)) (hb : 4 * b + 1 ≤ k) (T : ℕ) :
    ∃ x y, T < y ∧ y + k < x ∧ prodI y k ≤ (k - 1)! * common x y k ∧
      lcmInterval y k = p * common x y k ∧
      ∀ r, lcmInterval y k ∣ line x y k r ↔ ¬ p ∣ r := by
  have hpc : p.Coprime (Nat.lcmUpto k) := by
    rw [hp.coprime_iff_not_dvd,← lcmInterval_zero_eq_lcmUpto]
    intro h
    obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 1)
      (by simpa using h : p ^ 1 ∣ lcmInterval 0 k)
    rw [pow_one] at hi'
    have hh := mem_Ioc.mp hi
    exact (Nat.not_dvd_of_pos_of_lt hh.1 (by omega : i < p)) hi'
  let c := 2 * b + 1
  have hc : 0 < c ∧ c ≤ k := by unfold c; omega
  obtain ⟨y,hy,hy₀,hy₁⟩ := crt (Nat.lcmUpto_pos _) (pow_pos hp.pos _)
    (hpc.pow_left 2) (p - c) 0 T
  have hy₂ := hy₀.add_right c
  rw [Nat.sub_add_cancel (by omega : c ≤ p)] at hy₂
  have hy₃ : p ∣ y + c := (hy₂.dvd_iff (by rw [sq]; exact dvd_mul_right _ _)).mpr (dvd_refl _)
  have hyc : y + c ∈ Ioc y (y + k) := mem_Ioc.mpr (by omega)
  have hd := hy₃.trans (dvd_lcmInterval (mem_Ioc.mp hyc).1 (mem_Ioc.mp hyc).2)
  obtain ⟨N,hM⟩ := hd
  have hn : 0 < N := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at hM
    exact (lcmInterval_pos y k).ne' hM)
  have hN : p.Coprime N := by
    rw [hp.coprime_iff_not_dvd]
    intro hd'
    have hf : p ^ 2 ∣ lcmInterval y k := by
      rw [hM,sq]
      exact Nat.mul_dvd_mul_left _ hd'
    obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 2) hf
    have hi₀ := same hi hyc (by omega : k ≤ p)
      ((show p ∣ p ^ 2 by rw [sq]; exact dvd_mul_right _ _).trans hi') hy₃
    rw [hi₀] at hi'
    exact (Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.one_lt] : p < p ^ 2))
      ((hy₂.dvd_iff (dvd_refl _)).mp hi')
  obtain ⟨x,hx,hx₀,hx₁⟩ := crt hn hp.pos hN 1 y (y + k)
  obtain ⟨_,hmiss,hline⟩ := SlopeMask.profile hp hu hb hl hx₀ hy₃
  have hNY : N ∣ lcmInterval y k := by rw [hM]; exact dvd_mul_left _ _
  have hNX := transfer hx₁ hNY
  have hNG : N ∣ common x y k := Nat.dvd_gcd hNX hNY
  have hG : common x y k = N := by
    have hgp : p.Coprime (common x y k) := hp.coprime_iff_not_dvd.mpr
      (fun h => hmiss (h.trans (Nat.gcd_dvd_left _ _)))
    have hgy : common x y k ∣ p * N := hM ▸ (show common x y k ∣ lcmInterval y k from
      Nat.gcd_dvd_right _ _)
    exact Nat.dvd_antisymm (hgp.symm.dvd_of_dvd_mul_left hgy) hNG
  have hpk : p ≤ k ^ 2 := hu.trans (by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hc.2)
  refine ⟨x,y,hy,hx,size hk hpk (Nat.modEq_zero_iff_dvd.mp hy₁) hM hNX,by rw [hG,hM],?_⟩
  intro r
  rw [← hline r]
  exact ⟨fun h => (show p ∣ lcmInterval y k by rw [hM]; exact dvd_mul_right _ _).trans h,
    fun h => by rw [hM]; exact hN.mul_dvd_of_dvd_of_dvd h (hNG.trans (lower _ _ _ _))⟩

theorem quadratic (hk : 21 ≤ k) (T : ℕ) :
    ∃ x y p : ℕ, T < y ∧ y + k < x ∧ prodI y k ≤ (k - 1)! * common x y k ∧
      p.Prime ∧ k ^ 2 < 25 * p ∧ lcmInterval y k = p * common x y k ∧
      ∀ r, lcmInterval y k ∣ line x y k r ↔ ¬ p ∣ r := by
  let b := (k - 1) / 4
  have hb : 5 ≤ b := by unfold b; omega
  have hk' : 4 * b + 1 ≤ k ∧ k ≤ 4 * b + 4 := by unfold b; omega
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (b ^ 2) (by positivity)
  have hpk : k + 1 < p := by nlinarith [hk'.2]
  obtain ⟨x,y,hy,hx,ha,h₁,h₂⟩ := isolated hk hp hpk (by nlinarith : p ≤ b * (2 * b + 1)) hk'.1 T
  refine ⟨x,y,p,hy,hx,ha,hp,?_,h₁,h₂⟩
  nlinarith [Nat.pow_le_pow_left (show k ≤ 5 * b by omega) 2]

end Erdos677.SlopeReverse
