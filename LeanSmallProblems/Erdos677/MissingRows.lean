module

public import LeanSmallProblems.Erdos677.Escape

/-!
# 未共享素数幂所占的行数

对任意预先指定的吸收因子，先估计剩余行最小公倍数的必要贡献，再估计行数。
行失败在这里专指存在未共享且未被吸收的素数幂，不指逐格周期同余失败。
-/

@[expose] public section
namespace Erdos677.Alignment
open Finset Period

variable {m n k s t a T J E N V : ℕ}

/-- V 可以取任意一个能覆盖所有剩余素数幂的正整数。 -/
theorem residual (hk : 2 ≤ k) (hm : n + k ≤ m) (ht : 0 < t) (hs : 0 < s)
    (hc : s.Coprime t) (hr : rate s t ≤ T) (ha : a = count m n k s t)
    (hw : spans m n k s t (T * k)) (hh : (k - 1) * 4 ^ T * J ≤ m)
    (he : 0 < E) (hn : N = Nat.lcmUpto (T * (k - a)) * E) (hv : 0 < V)
    (h : ∀ p e : ℕ, p.Prime → T * (k - a) < p ^ e → p ^ e ∣ lcmInterval m k →
      ¬ p ^ e ∣ lcmInterval n k → ¬ p ^ e ∣ N → p ^ e ∣ V) :
    (k - 1) * coef n m k * s ^ a * J ^ (k - a) < E * (V / V.gcd N) := by
  have hn' : 0 < N := hn.symm ▸ Nat.mul_pos (Nat.lcmUpto_pos _) he
  have hv' := Nat.div_pos (Nat.gcd_le_left N hv) (Nat.gcd_pos_of_pos_left N hv)
  by_contra! hb
  obtain ⟨p,e,hp,hq,hd,h₁,h₂⟩ := escape hk hm ht hs hc hr ha hw hh (Nat.mul_pos he hv') hb
  rw [← mul_assoc,← hn] at h₂
  have h₃ : ¬ p^e ∣ N := fun hd' ↦ h₂ (dvd_mul_of_dvd_left hd' _)
  exact h₂ ((h p e hp hq hd h₁ h₃).trans ((Packets.outside_iff hn').mp dvd_rfl))

/-- 存在右侧素数幂既不整除左侧最小公倍数又不整除 N 的行。 -/
def missing (m n k N : ℕ) : Finset ℕ :=
  (Ioc m (m+k)).filter (fun x ↦ ¬ x ∣ Nat.lcm (lcmInterval n k) N)

theorem rows (hk : 2 ≤ k) (hm : n + k ≤ m) (ht : 0 < t) (hs : 0 < s)
    (hc : s.Coprime t) (hr : rate s t ≤ T) (ha : a = count m n k s t)
    (hw : spans m n k s t (T * k)) (hh : (k - 1) * 4 ^ T * J ≤ m)
    (he : 0 < E) (hn : N = Nat.lcmUpto (T * (k - a)) * E) :
    (k - 1) * coef n m k * s ^ a * J ^ (k - a) < E * (m + k) ^ #(missing m n k N) := by
  let S := missing m n k N
  have hx : ∀ x ∈ S, m < x ∧ x ≤ m+k := fun _ h ↦ mem_Ioc.mp (mem_filter.mp h).1
  have hpos : 0 < ∏ x ∈ S, x := prod_pos fun x h ↦ Nat.zero_lt_of_lt (hx x h).1
  have hd : S.lcm id ∣ ∏ x ∈ S, x := Finset.lcm_dvd fun x h ↦ dvd_prod_of_mem id h
  have hv : 0 < S.lcm id := Nat.pos_of_dvd_of_pos hd hpos
  apply lt_of_lt_of_le (residual hk hm ht hs hc hr ha hw hh he hn hv ?_)
  · apply Nat.mul_le_mul_left
    exact ((Nat.div_le_self _ _).trans (Nat.le_of_dvd hpos hd)).trans
      (prod_le_pow_card _ _ _ fun x h ↦ (hx x h).2)
  intro p e hp _ hdv h₁ h₂
  have he' : 0 < e := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h₂)
  obtain ⟨x,hx',hdx⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hdv
  apply hdx.trans
  apply Finset.dvd_lcm (f := id)
  refine mem_filter.mpr ⟨hx',fun hh' ↦ ?_⟩
  have hu := lcmInterval_pos n k
  have hn' : 0 < N := hn.symm ▸ Nat.mul_pos (Nat.lcmUpto_pos _) he
  have hq := (hp.pow_dvd_iff_le_factorization (Nat.lcm_pos hu hn').ne').mp (hdx.trans hh')
  rw [Nat.factorization_lcm hu.ne' hn'.ne', Finsupp.sup_apply, le_max_iff] at hq
  exact hq.elim (fun h ↦ h₁ ((hp.pow_dvd_iff_le_factorization hu.ne').mpr h))
    (fun h ↦ h₂ ((hp.pow_dvd_iff_le_factorization hn'.ne').mpr h))

end Erdos677.Alignment
