module

public import LeanSmallProblems.Erdos677.SlopeMeet

/-!
# 全表大小下只需两个整数方向

一个缺失的素数幂不可能在 r 和 r*s 两次被误认，只要 r,s 同时含有
该素数的一个足够大的幂。斜率只依赖 k 时有显式但很大的选择。
-/

@[expose] public section
namespace Erdos677.SlopePair
open Finset SlopeCode SlopeMeet Alignment.Sieve
open scoped Nat

variable {x y k p e a B r s : ℕ}

lemma nested (hp : p.Prime) (ha : a ∣ p ^ e) {b : ℕ} (hb : b ∣ p ^ e) :
    a ∣ b ∨ b ∣ a := by
  obtain ⟨u,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  rcases le_total u v with h|h
  · exact Or.inl (Nat.pow_dvd_pow _ h)
  exact Or.inr (Nat.pow_dvd_pow _ h)

/-- 这里 a 只需是 p 的幂且不小于 k。 -/
theorem pair (hp : p.Prime) (he : 0 < e) (ha : ∃ d, a = p ^ d)
    (hk : k ≤ a) (hr : a ∣ r) (hs : a ∣ s) (hy : p ^ e ∣ lcmInterval y k)
    (h : hit x y k (p ^ e) r) (h' : hit x y k (p ^ e) (r * s)) :
    p ^ e ∣ lcmInterval x k := by
  obtain ⟨i,hi,j,hj,h₁⟩ := h
  obtain ⟨u,hu,v,_,h₂⟩ := h'
  obtain ⟨w,hw,hw'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hy
  by_contra hn
  have hq : ¬ p ^ e ∣ r * a := by
    intro hd
    have h₃ := hd.trans (Nat.mul_dvd_mul_left r hs)
    exact hn (((h₂.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_left h₃ v)).trans
      (dvd_lcmInterval (mem_Ioc.mp hu).1 (mem_Ioc.mp hu).2))
  have hd : a ∣ p ^ e := by
    obtain ⟨d,rfl⟩ := ha
    rcases le_total d e with hb|hb
    · exact Nat.pow_dvd_pow _ hb
    exact (hq (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ hb) _)).elim
  have hu' := (h₂.dvd_iff hd).mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr s) v)
  have hi' := (h₁.dvd_iff hd).mpr (dvd_mul_of_dvd_left hr j)
  have hu₀ := same hu hi hk hu' hi'
  subst u
  have heq := h₁.symm.trans h₂
  rw [mul_assoc] at heq
  have h₃ := heq.cancel_left_div_gcd (pow_pos hp.pos e)
  have hd' : a ∣ p ^ e / (p ^ e).gcd r := by
    rcases nested hp hd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (p ^ e) r)) with h|h
    · exact h
    apply (hq _).elim
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left (p ^ e) r)] using
      Nat.mul_dvd_mul (Nat.gcd_dvd_right (p ^ e) r) h
  have hj' := (h₃.dvd_iff hd').mpr (dvd_mul_of_dvd_left hs v)
  have hj₀ := same hj hw hk hj' (hd.trans hw')
  subst w
  exact hn (((h₁.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right hw' r)).trans
    (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2))

lemma layer (hp : p.Prime) (hb : p ≤ B) (hk : k ^ 2 ≤ B) :
    ∃ a, (∃ d, a = p ^ d) ∧ k ≤ a ∧ a ∣ Nat.lcmUpto B := by
  have hB : 0 < B := hp.pos.trans_le hb
  by_cases h : k ≤ p
  · exact ⟨p,⟨1,by simp⟩,h,Cross.upto hp.pos hb⟩
  refine ⟨p ^ p.log B,⟨_,rfl⟩,?_,Cross.upto (pow_pos hp.pos _) (Nat.pow_log_le_self p hB.ne')⟩
  have hh := Nat.lt_pow_succ_log_self hp.one_lt B
  rw [pow_succ] at hh
  by_contra! ht
  exact (hk.trans_lt hh).not_ge (by rw [sq]; exact Nat.mul_le_mul ht.le (by omega))

lemma price (hk : 0 < k) (ha : prodI y k ≤ (k - 1)! * common x y k) :
    lcmInterval y k ≤ 4 ^ k * common x y k := by
  rw [common, Nat.gcd_comm] at ha
  have he := JetFirst.floor hk ha
  obtain ⟨t,_,ht,h⟩ := Cross.scale hk y
  rw [h,mul_comm _ t]
  have hb := (Nat.le_of_dvd (Nat.lcmUpto_pos k) ht).trans (lcmUpto_le_four_pow k)
  exact Nat.mul_le_mul hb (by rw [common,Nat.gcd_comm]; exact he)

theorem recover (hk : k ^ 2 ≤ B) (hb : lcmInterval y k ≤ B * common x y k)
    (hr : Nat.lcmUpto B ∣ r) (hs : Nat.lcmUpto B ∣ s) :
    (lcmInterval y k).gcd ((line x y k r).gcd (line x y k (r * s))) = common x y k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases h : e = 0
    · simp [h]
    have he := Nat.pos_of_ne_zero h
    obtain ⟨hy,h'⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp h'
    apply Nat.dvd_gcd _ hy
    by_cases hx : p ^ e ∣ lcmInterval x k
    · exact hx
    have hg : common x y k ∣ lcmInterval y k := Nat.gcd_dvd_right _ _
    obtain ⟨u,hu⟩ := hg
    have hu' : 0 < u := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,mul_zero] at hu
      exact (lcmInterval_pos y k).ne' hu)
    have hu₀ : u ≤ B := by
      rw [hu,mul_comm B] at hb
      exact Nat.le_of_mul_le_mul_left hb (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))
    have hp' : p ∣ u := by
      by_contra hn
      have hc := (hp.coprime_iff_not_dvd.mpr hn).pow_left e
      rw [hu] at hy
      exact hx ((hc.dvd_of_dvd_mul_right hy).trans (Nat.gcd_dvd_left _ _))
    obtain ⟨a,ha,hk',hd'⟩ := layer hp ((Nat.le_of_dvd hu' hp').trans hu₀) hk
    exact pair hp he ha hk' (hd'.trans hr) (hd'.trans hs) hy
      ((power hp he).mp h₁) ((power hp he).mp h₂)
  exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd (lower _ _ _ _) (lower _ _ _ _))

theorem full (hk : 0 < k) (ha : prodI y k ≤ (k - 1)! * common x y k)
    (hr : Nat.lcmUpto (4 ^ k) ∣ r) (hs : Nat.lcmUpto (4 ^ k) ∣ s) :
    (lcmInterval y k).gcd ((line x y k r).gcd (line x y k (r * s))) = common x y k := by
  have hh := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 2
  rw [← pow_mul,mul_comm k,pow_mul,show 2 ^ 2 = 4 by decide] at hh
  exact recover hh (price hk ha) hr hs

end Erdos677.SlopePair
