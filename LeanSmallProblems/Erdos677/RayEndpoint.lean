module

public import LeanSmallProblems.Erdos677.RayJointPin

/-!
# 紧邻奇素数幂的长度

k = l^e+1 时，所有 l 的幂层都只多一个位置。若 l ∣ p，l ∤ qB，
则真实周期系数迫使 l^e ∣ g。配对积只余一个非平凡因子。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {k m n g p q l e Q d : ℕ}

theorem endpoint_extra (a : ℕ) (hq : 0 < Q) (hd : d ∣ Q) (ho : d.Coprime 2) :
    extra a (Q + 1) d = Q / d - 1 + if d ∣ center a (Q + 1) then 1 else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hq' := Nat.div_pos (Nat.le_of_dvd hq hd) hp
  have hx : d ∣ center a (Q + 1) ↔ d ∣ a + 1 := by
    rw [show center a (Q + 1) = 2 * (a + 1) + Q by unfold center; omega, Nat.dvd_add_left hd]
    exact ⟨ho.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩
  have ht : (a + (Q+1)) / d = (a+1) / d + Q / d := by
    conv_lhs => rw [show a + (Q+1) = (a+1) + d * (Q/d) by rw [Nat.mul_div_cancel' hd]; omega]
    exact Nat.add_mul_div_left _ _ hp
  rw [extra, ht, Nat.succ_div]
  simp only [hx]
  omega

theorem endpoint_layers (hl : l.Prime) (ho : l ≠ 2) (hk : k = l ^ e + 1) (a : ℕ) :
    (loss a k).factorization l =
      (∑ j ∈ Ioc 0 e, (l ^ e / l ^ j - 1)) + min e ((center a k).factorization l) := by
  have he : Nat.log l (k-1) ≤ e := by rw [hk, Nat.add_sub_cancel, Nat.log_pow hl.one_lt]
  have hp : 0 < center a k := by unfold center; omega
  have hd : l.Coprime 2 := (Nat.coprime_two_left.mpr (hl.odd_of_ne_two ho)).symm
  have hc : (∑ j ∈ Ioc 0 e, if l ^ j ∣ center a k then 1 else 0 : ℕ) =
      min e ((center a k).factorization l) := by
    rw [sum_boole, show {j ∈ Ioc 0 e | l ^ j ∣ center a k} =
        Ioc 0 (min e ((center a k).factorization l)) by
      ext j
      simp only [mem_filter, mem_Ioc, hl.pow_dvd_iff_le_factorization hp.ne']
      omega, Nat.card_Ioc, Nat.sub_zero, Nat.cast_id]
  rw [layers a hl he, ← hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hk]
  exact endpoint_extra a (pow_pos hl.pos _) (pow_dvd_pow l (mem_Ioc.mp hi).2) (hd.pow_left _)

theorem endpoint_forced (hl : l.Prime) (ho : l ≠ 2) (hk : k = l ^ e + 1)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : l ∣ p) (hq : ¬ l ∣ q) (hB : ¬ l ∣ coef m n k) : l ^ e ∣ g := by
  have hm : 0 < p * g := by rw [← hx]; unfold center; omega
  have hn : 0 < q * g := by rw [← hy]; unfold center; omega
  have hg := Nat.pos_of_mul_pos_left hm
  have hp₀ := Nat.pos_of_mul_pos_right hm
  have hq₀ := Nat.pos_of_mul_pos_right hn
  have hs := hl.factorization_pos_of_dvd hp₀.ne' hp
  have hf := Nat.factorization_eq_zero_of_not_dvd hB
  rw [coef, Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (loss_pos _ _).ne' (loss_pos _ _).ne', Finsupp.inf_apply,
    endpoint_layers hl ho hk m, endpoint_layers hl ho hk n, hx, hy,
    Nat.factorization_mul hp₀.ne' hg.ne', Nat.factorization_mul hq₀.ne' hg.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq] at hf
  rw [hl.pow_dvd_iff_le_factorization hg.ne']
  omega

theorem endpoint_unit (hl : l.Prime) (ho : l ≠ 2) (he : 0 < e)
    (hk : k = l ^ e + 1) (hg : l ^ e ∣ g) (hg₀ : 0 < g) :
    ¬ l ∣ offsetUnit g k := by
  have h₂ : 2 < l := lt_of_le_of_ne hl.two_le (Ne.symm ho)
  have hk₀ : 0 < k := by omega
  have hu : Nat.log l k = e := by
    rw [Nat.log_eq_iff (.inl he.ne'), hk, pow_succ]
    have h := pow_pos hl.pos e
    constructor
    · omega
    · nlinarith
  have hf := (Nat.factorization_le_iff_dvd (offsetLcm_pos k).ne'
    (Nat.lcmUpto_pos _).ne').mpr (offset_dvd_length k) l
  rw [Nat.factorization_lcmUpto _ hl, hu] at hf
  have ht := (hl.pow_dvd_iff_le_factorization hg₀.ne').mp hg
  have hv : 0 < offsetUnit g k :=
    Nat.div_pos (Nat.gcd_le_right _ (offsetLcm_pos k))
      (Nat.gcd_pos_of_pos_right _ (offsetLcm_pos k))
  intro hd
  have h := hl.factorization_pos_of_dvd hv.ne' hd
  rw [offsetUnit, Nat.factorization_div (Nat.gcd_dvd_right _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd hg₀.ne' (offsetLcm_pos k).ne', Finsupp.inf_apply] at h
  omega

theorem endpoint_tail (hl : l.Prime) (hk : k = l ^ e + 1)
    {i : ℕ} (hi : i ∈ Ioc 0 (k / 2)) (h : i ≠ 1) : l ∣ offsetQuot k i := by
  have h₀ := mem_Ioc.mp hi
  have h₁ : 1 ∈ Ioc 0 (k / 2) := mem_Ioc.mpr ⟨by omega, by omega⟩
  have hd : l ^ e ∣ offsetLcm k := by
    have ht := Finset.dvd_lcm (f := fun j ↦ k + 1 - 2*j) h₁
    rwa [show k + 1 - 2*1 = l ^ e by omega] at ht
  have hh : (k + 1 - 2 * i) * offsetQuot k i = offsetLcm k :=
    Nat.mul_div_cancel' (Finset.dvd_lcm (f := fun j ↦ k + 1 - 2*j) hi)
  rw [← hh] at hd
  by_contra hb
  have hn := ((hl.coprime_iff_not_dvd.mpr hb).pow_left e).dvd_of_dvd_mul_right hd
  have := Nat.le_of_dvd (by omega : 0 < k + 1 - 2*i) hn
  omega

theorem endpoint_product (hl : l.Prime) (hk : k = l ^ e + 1) (hk₀ : 2 ≤ k) (g s : ℕ) :
    let v : ZMod l := offsetUnit g k
    let u : ZMod l := (reducedScale g k : ZMod l) * offsetQuot k 1
    (centeredProduct k g s : ZMod l) =
      (v ^ 2 - ((s : ZMod l) * u) ^ 2) * (v ^ 2) ^ ((Ioc 0 (k / 2)).erase 1).card := by
  intro v u
  let I := Ioc 0 (k / 2)
  have h₁ : 1 ∈ I := mem_Ioc.mpr ⟨by omega, by omega⟩
  let f (i : ℕ) : ZMod l :=
    v ^ 2 - ((s : ZMod l) * reducedScale g k * offsetQuot k i) ^ 2
  have h₀ : (centeredProduct k g s : ZMod l) = ∏ i ∈ I, f i := by
    unfold centeredProduct
    push_cast
    rfl
  rw [h₀, ← mul_prod_erase _ f h₁]
  have ht : ∀ i ∈ I.erase 1, f i = v ^ 2 := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_erase.mp hi
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (endpoint_tail hl hk hi₂ hi₁)
    simp [f, hz]
  rw [prod_eq_pow_card ht]
  unfold f u
  rw [mul_assoc]

/-- 任意奇素数幂加一的长度。在指定方向上，B(B−A) 必为模 l 的平方。
仅要求 l ∤ B。A 为另一侧的真实周期系数。 -/
theorem endpoint_square (hl : l.Prime) (ho : l ≠ 2) (he : 0 < e)
    (hk : k = l ^ e + 1) (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : l ∣ p) (hq : ¬ l ∣ q) (hB : ¬ l ∣ coef m n k)
    (h : lcmInterval m k = lcmInterval n k) :
    IsSquare ((coef m n k : ZMod l) * (coef m n k - (coef n m k : ZMod l))) := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hg₀ := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hg := endpoint_forced hl ho hk hx hy hp hq hB
  have hu := endpoint_unit hl ho he hk hg hg₀
  have hv : (offsetUnit g k : ZMod l) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hu
  have hp₀ := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  have hk₀ : 2 ≤ k := by have := pow_pos hl.pos e; omega
  have hpar : k % 2 = 0 := by
    obtain ⟨b,hb⟩ := ((hl.odd_of_ne_two ho).pow : Odd (l ^ e))
    omega
  have hh := centered_pairs hx hy (paired_from_product hx hy ((exact_ratio _ _ _).mp h))
  simp only [hpar, pow_zero, mul_one] at hh
  have hv₁ := congrArg (Int.cast : ℤ → ZMod l) hh
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    endpoint_product hl hk hk₀ g p, endpoint_product hl hk hk₀ g q, hp₀, zero_mul,
    zero_pow (by decide : 2 ≠ 0), sub_zero, mul_right_comm,
    mul_right_comm _ _ (coef m n k : ZMod l)]
    at hv₁
  have ht := mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hv)) hv₁
  refine ⟨(coef m n k : ZMod l) * (q * ((reducedScale g k : ZMod l) * offsetQuot k 1)) /
    offsetUnit g k, ?_⟩
  field_simp
  linear_combination -(coef m n k : ZMod l) * ht

/-- 周期系数比为 1:2 时，一次排除两个模 8 剩余类的全部幂次和起点。 -/
theorem endpoint_two (hl : l.Prime) (h₈ : l % 8 = 3 ∨ l % 8 = 5)
    (he : 0 < e) (hk : k = l ^ e + 1)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : l ∣ p) (hq : ¬ l ∣ q) (hA : coef n m k = 1) (hB : coef m n k = 2) :
    lcmInterval m k ≠ lcmInterval n k := by
  let _ : Fact l.Prime := ⟨hl⟩
  have ho : l ≠ 2 := by omega
  have hb : ¬ l ∣ coef m n k := by
    rw [hB]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  intro H
  have hs := endpoint_square hl ho he hk hx hy hp hq hb H
  rw [hA, hB, Nat.cast_two, Nat.cast_one, show (2 : ZMod l) - 1 = 1 by ring, mul_one] at hs
  have := (ZMod.exists_sq_eq_two_iff ho).mp hs
  omega

end Erdos677.Ray
