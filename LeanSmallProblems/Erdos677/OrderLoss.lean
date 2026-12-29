module

public import LeanSmallProblems.Erdos677.IntegerSpan

/-!
# 区间先后顺序和额外损耗的联合整除

早段容不下晚段新出现的素数幂。晚段内部的重复命中另计，
两笔费用由同一份全表大小支付。
-/

@[expose] public section
namespace Erdos677.OrderLoss
open Finset Period Alignment.Sieve
open scoped Nat

variable {x y k a b p N : ℕ}

def budget (x y k : ℕ) : Prop := prodI y k ≤ (k - 1)! * common y x k

theorem necessary (hk : 0 < k) (h : lcmInterval y k = lcmInterval x k) :
    budget x y k := by
  have hh := prod_le_of_lcmInterval_eq hk h
  rw [prod_Ioc_eq_prodI] at hh
  rwa [budget, common, h, Nat.gcd_self]

/-- 不需要假设相等或单向整除。 -/
theorem ordered (hm : x + k ≤ y) :
    common y x k * Nat.lcmUpto (y + k) ∣ lcmInterval y k * Nat.lcmUpto y := by
  have hd : lcmInterval x k ∣ Nat.lcmUpto y := by
    apply Finset.lcm_dvd
    intro i hi
    have := mem_Ioc.mp hi
    exact Cross.upto (by omega : 0 < i) (by omega : i ≤ y)
  have he : Nat.lcmUpto (y + k) ∣ (lcmInterval y k).lcm (Nat.lcmUpto y) := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    apply Finset.lcm_dvd
    intro i hi
    have h := mem_Ioc.mp hi
    rcases le_or_gt i y with h₁|h₁
    · exact (Cross.upto h.1 h₁).trans (Nat.dvd_lcm_right _ _)
    exact (dvd_lcmInterval h₁ (by omega : i ≤ y + k)).trans (Nat.dvd_lcm_left _ _)
  rw [← Nat.gcd_mul_lcm (lcmInterval y k) (Nat.lcmUpto y)]
  exact Nat.mul_dvd_mul (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans hd)) he

lemma levels (hp : p.Prime) (ha : 0 < a) (hn : p.log a ≤ N) :
    (Nat.lcmUpto a).factorization p =
      ∑ e ∈ Ioc 0 N, if p ^ e ≤ a then 1 else 0 := by
  rw [Nat.factorization_lcmUpto _ hp, sum_boole]
  have hi : {e ∈ Ioc 0 N | p ^ e ≤ a} = Ioc 0 (p.log a) := by
    ext e
    simp only [mem_filter, mem_Ioc, ← Nat.le_log_iff_pow_le hp.one_lt ha.ne']
    omega
  simp [hi]

/-- 任意一段额外命中的层，都能和零起点的基准损耗同时保留。 -/
theorem charge (ha : 0 < a) (hb : 0 < b)
    (h : ∀ q, a < q → q ≤ b → extra 0 k q < extra y k q) :
    loss 0 k * Nat.lcmUpto b ∣ loss y k * Nat.lcmUpto a := by
  have h₀ := (loss_pos 0 k).ne'
  have h₁ := (loss_pos y k).ne'
  have h₂ := (Nat.lcmUpto_pos a).ne'
  have h₃ := (Nat.lcmUpto_pos b).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero h₀ h₃) (mul_ne_zero h₁ h₂)]
  intro p hp
  let N := max (p.log (k - 1)) (max (p.log a) (p.log b))
  have hn : p.log (k - 1) ≤ N := le_max_left _ _
  have hna : p.log a ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnb : p.log b ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [Nat.factorization_mul h₀ h₃, Nat.factorization_mul h₁ h₂, Finsupp.add_apply,
    Finsupp.add_apply, layers 0 hp hn, layers y hp hn, levels hp ha hna, levels hp hb hnb,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have hbase : extra 0 k (p ^ e) ≤ extra y k (p ^ e) := by
    unfold extra
    rw [zero_add, Nat.zero_div, Nat.add_div (a := y) (pow_pos hp.pos e)]
    omega
  specialize h (p ^ e)
  split_ifs <;> omega

theorem cost (hk : 0 < k) (hm : x + k ≤ y) (hs : budget x y k)
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ q, a < q → q ≤ b → extra 0 k q < extra y k q) :
    k * Nat.lcmUpto (y + k) * Nat.lcmUpto b ≤
      Nat.lcmUpto k * Nat.lcmUpto y * Nat.lcmUpto a := by
  have hm' := lcmInterval_pos y k
  have ho := Nat.le_of_dvd (Nat.mul_pos hm' (Nat.lcmUpto_pos y)) (ordered hm)
  have hf := Nat.le_of_dvd (Nat.mul_pos (loss_pos y k) (Nat.lcmUpto_pos a)) (charge ha hb h)
  have hh : loss 0 k * Nat.lcmUpto k = (k - 1)! * k := by
    rw [← lcmInterval_zero_eq_lcmUpto, recover, prodI_eq_factorial_mul_choose, zero_add,
      Nat.choose_self, mul_one, mul_comm _ k, Nat.mul_factorial_pred hk.ne']
  have hw : loss y k * Nat.lcmUpto (y + k) ≤ (k - 1)! * Nat.lcmUpto y := by
    apply Nat.le_of_mul_le_mul_right _ hm'
    calc
      _ = prodI y k * Nat.lcmUpto (y + k) := by rw [← recover]; ring
      _ ≤ (k - 1)! * common y x k * Nat.lcmUpto (y + k) := Nat.mul_le_mul_right _ hs
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc, mul_comm (Nat.lcmUpto y)]
        exact Nat.mul_le_mul_left _ ho
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos (k - 1)) (loss_pos 0 k))
  calc
    _ = (k - 1)! * k * (loss 0 k * Nat.lcmUpto b) * Nat.lcmUpto (y + k) := by ring
    _ ≤ (k - 1)! * k * (loss y k * Nat.lcmUpto a) * Nat.lcmUpto (y + k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
    _ = loss 0 k * Nat.lcmUpto k * Nat.lcmUpto a *
        (loss y k * Nat.lcmUpto (y + k)) := by rw [hh]; ring
    _ ≤ loss 0 k * Nat.lcmUpto k * Nat.lcmUpto a * ((k - 1)! * Nat.lcmUpto y) :=
      Nat.mul_le_mul_left _ hw
    _ = _ := by ring

/-- 取 n = ⌊2y/k⌋ 后，(y/n,(y+k)/(n+1)] 的每一层都有额外损耗。 -/
theorem slice (hk : 2 ≤ k) (hy : k ≤ y) :
    ∃ n a b : ℕ, 2 ≤ n ∧ n * k ≤ 2 * y ∧ k ≤ 2 * a + 1 ∧ a ≤ k ∧
      k ≤ 2 * b + 1 ∧ b ≤ k ∧ 4 * (n + 1) * a + k < 4 * (n + 1) * (b + 1) ∧
      ∀ q, a < q → q ≤ b → extra 0 k q < extra y k q := by
  let n := 2 * y / k
  have hp : 0 < k := by omega
  have hn : 2 ≤ n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hn' : n * k ≤ 2 * y := Nat.div_mul_le_self _ _
  have hn₁ : 2 * y < (n + 1) * k := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  let a := y / n
  let b := (y + k) / (n + 1)
  have ha : a * n ≤ y := Nat.div_mul_le_self _ _
  have hb : b * (n + 1) ≤ y + k := Nat.div_mul_le_self _ _
  have ha' : y < (a + 1) * n := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp (by omega)
  have hb' : y + k < (b + 1) * (n + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 1)).mp (by omega)
  have hal : k ≤ 2 * a + 1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left n (show 2 * (a + 1) ≤ k by omega)]
  have hbl : k ≤ 2 * b + 1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (n + 1) (show 2 * (b + 1) ≤ k by omega)]
  have hau : a ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    nlinarith
  have hbu : b ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n + 1 by omega)
    nlinarith
  refine ⟨n,a,b,hn,hn',hal,hau,hbl,hbu,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := n)
    nlinarith [Nat.mul_le_mul_left (n + 1) ha, Nat.mul_le_mul_left n hb']
  intro q hq hq'
  have hv : 0 < q := by omega
  have hl : y / q < n := (Nat.div_lt_iff_lt_mul hv).mpr
    (by nlinarith [Nat.mul_le_mul_left n (show a + 1 ≤ q by omega)])
  have hu : n + 1 ≤ (y + k) / q := (Nat.le_div_iff_mul_le hv).mpr
    (by nlinarith [Nat.mul_le_mul_left (n + 1) hq'])
  have h₀ : k / q < 2 := (Nat.div_lt_iff_lt_mul hv).mpr (by omega)
  unfold extra
  rw [zero_add, Nat.zero_div]
  omega

end Erdos677.OrderLoss
