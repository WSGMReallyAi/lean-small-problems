module

public import LeanSmallProblems.Erdos677.RationalGrowth

/-!
# 用同一个真实公因数给出相交带内分母的上界和下界

数量级参数 t 满足 k·4^t ≤ y。至少有一个实际格子在公因数大于 k·t
的尺度上命中。反过来每个带内的分母都要大于 (t-1)/6。
-/

@[expose] public section
namespace Erdos677.RationalScale
open Finset Alignment.Sieve RationalHeight OrderLoss

variable {x y k t h a b : ℕ}

theorem ray (hn : ¬ common y x k ∣ Nat.lcmUpto h) :
    ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ h < g ∧
      g * b ∈ Ioc x (x + k) ∧ g * a ∈ Ioc y (y + k) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hn
  push Not at hn
  obtain ⟨p,e,hp,hd,hl⟩ := hn
  have he : 0 < e := Nat.pos_of_ne_zero fun hz => hl (by simp [hz])
  have hq : h < p ^ e := lt_of_not_ge (fun hu => hl (Cross.upto (pow_pos hp.pos _) hu))
  obtain ⟨hy,hx⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hx
  obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hy
  have hi₀ : 0 < i := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
  have hj₀ : 0 < j := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
  have hg := Nat.gcd_pos_of_pos_left i hj₀
  refine ⟨j / j.gcd i,i / j.gcd i,j.gcd i,Nat.div_pos (Nat.gcd_le_left _ hj₀) hg,
    Nat.div_pos (Nat.gcd_le_right _ hi₀) hg,Nat.coprime_div_gcd_div_gcd hg,
    hq.trans_le (Nat.le_of_dvd hg (Nat.dvd_gcd hj' hi')),?_,?_⟩
  · rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem mass (hk : 0 < k) (hs : budget x y k) (ht : k * 4 ^ t ≤ y) :
    4 ^ (k * t) < common y x k := by
  have hm : (y + 1) ^ k ≤ k ^ k * common y x k :=
    ((pow_le_prodI y k).trans hs).trans (Nat.mul_le_mul_right _
      ((Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k)))
  apply Nat.lt_of_mul_lt_mul_left (a := k ^ k)
  rw [mul_comm k t,pow_mul,← mul_pow]
  exact (Nat.pow_lt_pow_left (by omega : k * 4 ^ t < y + 1) hk.ne').trans_le hm

theorem lower (hk : 2 ≤ k) (hm : x + k ≤ y) (hs : budget x y k) (ht : k * 4 ^ t ≤ y)
    (ha : 0 < a) (hb : 0 < b) (hw : band x y k a b) : t ≤ 6 * b := by
  have hh := ht.trans_lt (height hk hm hs ha hb le_rfl hw)
  by_contra! hn
  exact hh.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn))

theorem both (hk : 2 ≤ k) (hm : x + k ≤ y) (hs : budget x y k) (ht : k * 4 ^ t ≤ y) :
    ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ k * t < g ∧
      g * b ∈ Ioc x (x + k) ∧ g * a ∈ Ioc y (y + k) ∧ band x y k a b ∧
      t ≤ 6 * b ∧ k * t * b < x + k := by
  have hd : ¬ common y x k ∣ Nat.lcmUpto (k * t) := by
    intro h
    exact (mass (by omega) hs ht).not_ge
      ((Nat.le_of_dvd (Nat.lcmUpto_pos _) h).trans (lcmUpto_le_four_pow _))
  obtain ⟨a,b,g,ha,hb,hc,hg,hi,hj⟩ := ray hd
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp hj
  have hw : band x y k a b := by
    constructor
    · nlinarith [Nat.mul_le_mul_left a hl.le,Nat.mul_le_mul_left b hu']
    nlinarith [Nat.mul_le_mul_left b hl'.le,Nat.mul_le_mul_left a hu]
  exact ⟨a,b,g,ha,hb,hc,hg,hi,hj,hw,lower hk hm hs ht ha hb hw,
    (Nat.mul_lt_mul_of_pos_right hg hb).trans_le hu⟩

end Erdos677.RationalScale
