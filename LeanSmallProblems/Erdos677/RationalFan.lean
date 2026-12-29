module

public import LeanSmallProblems.Erdos677.RationalCapacity

/-!
# 行列式为一的两个向量之间，有限多个本原方向恢复共同整数

小素数幂用分子或分母为零的剩余类。大素数幂只需一族方向。
-/

@[expose] public section
namespace Erdos677.RationalFan
open Finset RationalRead Alignment.Sieve

variable {x y k a b c d q p e u v B : ℕ}

lemma vanish (hp : p.Prime) (hc : b.Coprime d) (hq : p ^ e ≤ B) :
    ∃ n, 0 < n ∧ n ≤ B ∧ (p ^ e ∣ mix b d n ∨ p ^ e ∣ mix d b n) := by
  by_cases hb : p ∣ b
  · have hd : ¬ p ∣ d := fun h =>
      hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hb h : p ∣ 1))
    obtain ⟨n,hn,h₁,h₂⟩ := zero (pow_pos hp.pos e)
      ((hp.coprime_iff_not_dvd.mpr hd).pow_left _) b
    exact ⟨n,hn,h₁.trans hq,Or.inr h₂⟩
  obtain ⟨n,hn,h₁,h₂⟩ := zero (pow_pos hp.pos e)
    ((hp.coprime_iff_not_dvd.mpr hb).pow_left _) d
  exact ⟨n,hn,h₁.trans hq,Or.inl h₂⟩

lemma axis (hc : u.Coprime v) (hv : q ∣ v) (hh : hit x y k q u v) :
    q ∣ lcmInterval x k := by
  obtain ⟨i,hi,j,_,h⟩ := hh
  unfold align at h
  have hi' := (h.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_left hv j)
  exact ((Nat.Coprime.of_dvd_left hv hc.symm).dvd_of_dvd_mul_left hi').trans
    (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)

lemma reverse (hh : hit x y k q u v) : hit y x k q v u := by
  obtain ⟨i,hi,j,hj,h⟩ := hh
  exact ⟨j,hj,i,hi,Nat.ModEq.symm h⟩

theorem recover (hk : 0 < k) (hp : p.Prime) (hd : b * c = a * d + 1)
    (h : ∀ n, 0 < n → n ≤ 8 * k ^ 2 →
      hit x y k (p ^ e) (mix a c n) (mix b d n) ∧
      hit x y k (p ^ e) (mix c a n) (mix d b n)) :
    p ^ e ∣ common x y k := by
  rcases le_total (8 * k ^ 2) (p ^ e) with hq|hq
  · exact RationalCapacity.large hk hp hq (separate hd _) fun n hn hu => (h n hn hu).1
  apply Nat.dvd_gcd
  · have hc : b.Coprime d := unit (r := c) (s := a) (by rw [mul_comm c b,hd])
    obtain ⟨n,hn,hu,ht⟩ := vanish hp hc hq
    rcases ht with ht|ht
    · exact axis (primitive hd n).1 ht (h n hn hu).1
    exact axis (primitive hd n).2 ht (h n hn hu).2
  have hc : a.Coprime c := (unit (s := d) (u := c) (r := b) (v := a) (by rw [hd,mul_comm d a])).symm
  obtain ⟨n,hn,hu,ht⟩ := vanish hp hc hq
  rcases ht with ht|ht
  · exact axis (primitive hd n).1.symm ht (reverse (h n hn hu).1)
  exact axis (primitive hd n).2.symm ht (reverse (h n hn hu).2)

def read (x y k a b c d : ℕ) :=
  (Ioc 0 (8 * k ^ 2)).gcd fun n => line x y k (mix a c n) (mix b d n)

theorem exactMeet (hk : 0 < k) (hd : b * c = a * d + 1) (x y : ℕ) :
    (read x y k a b c d).gcd (read x y k c d a b) = common x y k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hv
    by_cases he : e = 0
    · simp [he]
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hv
    apply recover hk hp hd
    intro n hn hu
    have ht : n ∈ Ioc 0 (8 * k ^ 2) := mem_Ioc.mpr ⟨hn,hu⟩
    exact ⟨(power hp (Nat.pos_of_ne_zero he)).mp (h₁.trans (Finset.gcd_dvd ht)),
      (power hp (Nat.pos_of_ne_zero he)).mp (h₂.trans (Finset.gcd_dvd ht))⟩
  exact Nat.dvd_gcd (Finset.dvd_gcd fun _ _ => lower _ _ _ _ _)
    (Finset.dvd_gcd fun _ _ => lower _ _ _ _ _)

end Erdos677.RationalFan
