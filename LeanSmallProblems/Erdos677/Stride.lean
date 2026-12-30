module

public import LeanSmallProblems.Erdos677.IntervalTransfer
public import LeanSmallProblems.Erdos677.Period
public import LeanSmallProblems.Erdos677.DerivativeMass

/-!
# 相邻窗口的精确倍率与不同步长的同值构造

向右一格后所需的最小补因子只看新端点及长度。
用分圆构造保留一个指定素数的超额，再把第一段整体扩大。
-/

@[expose] public section
namespace Erdos677.Stride
open Finset

variable {k x c n p a : ℕ}

/-- 比较任意倍数，不要求旧端点在低层。 -/
theorem shift_dvd (hk : 0 < k) (x r : ℕ) :
    lcmInterval (x+1) k ∣ lcmInterval x k * r ↔ x+k+1 ∣ Nat.lcmUpto k * r := by
  rw [← Packets.outside_iff (Nat.lcmUpto_pos k), ← Period.last_gcd,
    Packets.outside_iff (lcmInterval_pos x k)]
  constructor
  · exact fun h => (dvd_lcmInterval (by omega) (by omega)).trans h
  · intro h
    apply Finset.lcm_dvd
    intro i hi
    simp only [mem_Ioc] at hi
    change i ∣ _
    by_cases he : i = x+k+1
    · rwa [he]
    exact (dvd_lcmInterval (by omega) (by omega)).trans (dvd_mul_right _ _)

/-- 若旧端点整除低层，则新窗口恰好增长一个指定倍数。 -/
theorem shift_eq (hk : 0 < k) (hx : x + 1 ∣ Nat.lcmUpto k)
    (hc : ∀ r : ℕ, x+k+1 ∣ Nat.lcmUpto k * r ↔ c ∣ r) :
    lcmInterval (x+1) k = c * lcmInterval x k := by
  have hm : lcmInterval x k ∣ lcmInterval (x+1) k := by
    apply Finset.lcm_dvd
    intro i hi
    simp only [mem_Ioc] at hi
    change i ∣ _
    by_cases he : i = x+1
    · rw [he]
      exact hx.trans (Signal.base_dvd _ _)
    exact dvd_lcmInterval (by omega) (by omega)
  rw [mul_comm c]
  refine Nat.dvd_antisymm ((shift_dvd hk x c).mpr ((hc c).mpr dvd_rfl)) ?_
  obtain ⟨d, hd⟩ := hm
  have hcd := (hc d).mp ((shift_dvd hk x d).mp (dvd_of_eq hd))
  rw [hd]
  exact Nat.mul_dvd_mul_left _ hcd

/-- 在整个整除预算中只让 p 超出 a 层。 -/
theorem power_iff (hk : k.Prime) (hn : 1 < n) (hp : p.Prime) (hpk : p < k)
    (he : n * n.factorization p = Nat.log p k + a)
    (ho : ∀ q ∈ n.primeFactors, q ≠ p → q ^ (n * n.factorization q) < k) (r : ℕ) :
    k * n^n ∣ Nat.lcmUpto k * r ↔ p^a ∣ r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp [hr]
  have hkn : 0 < k * n^n := Nat.mul_pos hk.pos (pow_pos (by omega) _)
  have hl := Nat.lcmUpto_pos k
  have hv : ∀ q : ℕ, (n^n).factorization q = n * n.factorization q := by
    intro q
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hkg : k.factorization p = 0 := by
    simp [hk.factorization, hpk.ne]
  rw [← Nat.factorization_prime_le_iff_dvd hkn.ne' (Nat.mul_pos hl hr).ne',
    hp.pow_dvd_iff_le_factorization hr.ne', Nat.factorization_mul hk.ne_zero
      (pow_ne_zero _ (by omega)), Nat.factorization_mul hl.ne' hr.ne']
  constructor
  · intro h
    have h' := h p hp
    rw [Finsupp.add_apply, Finsupp.add_apply, hkg, hv, he, Nat.factorization_lcmUpto k hp] at h'
    omega
  intro h q hq
  rw [Finsupp.add_apply, Finsupp.add_apply, hv, Nat.factorization_lcmUpto k hq]
  by_cases hqp : q = p
  · subst q
    rw [hkg, he]
    omega
  by_cases hqn : q ∈ n.primeFactors
  · have hlt := ho q hqn hqp
    have hkq : k ≠ q := by
      intro heq
      have hvq := hq.factorization_pos_of_dvd (show n ≠ 0 by omega)
        (Nat.dvd_of_mem_primeFactors hqn)
      exact hlt.not_ge (heq.le.trans (Nat.le_self_pow (Nat.mul_pos (by omega) hvq).ne' q))
    have hg : k.factorization q = 0 := by
      simp [hk.factorization, hkq]
    rw [hg, zero_add]
    exact (Nat.le_log_of_pow_le hq.one_lt hlt.le).trans (Nat.le_add_right _ _)
  have hz : n.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
    hqn (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
  rw [hz, mul_zero, add_zero]
  have hd : k ∣ Nat.lcmUpto k := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hk.pos,le_rfl⟩)
  have hlk := (Nat.factorization_prime_le_iff_dvd hk.ne_zero hl.ne').mpr hd q hq
  rw [Nat.factorization_lcmUpto k hq] at hlk
  exact hlk.trans (Nat.le_add_right _ _)

/-- 分圆值负责旧端点，单素数的超额负责新端点。放大后两列严格分离。 -/
theorem cyclotomic_stride (hk : k.Prime) (hn : 2 ≤ n) (hp : p.Prime) (hpk : p < k)
    (ha : 0 < a) (he : n * n.factorization p = Nat.log p k + a)
    (ho : ∀ q ∈ n.primeFactors, q ≠ p → q ^ (n * n.factorization q) < k)
    (ht : (n + 1) ^ n.totient < k) :
    let N := n^n-1
    let y := k*N
    let x := y-1
    (Ioc x (x+k)).lcm (fun i => p^a * i) = lcmInterval y k ∧
    y+k < p^a * (x+1) ∧ N * prodI y k = (N+1) * prodI x k := by
  let N := n^n-1
  have hpow : 4 ≤ n^n := by
    calc
      4 = 2^2 := by norm_num
      _ ≤ n^2 := Nat.pow_le_pow_left hn _
      _ ≤ n^n := Nat.pow_le_pow_right (by omega) hn
  have hN : 2 ≤ N := by unfold N; omega
  have hpos := Nat.mul_pos hk.pos (show 0 < N by omega)
  have hy : k*N-1+1 = k*N := Nat.sub_add_cancel hpos
  have hl : k ∣ Nat.lcmUpto k := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hk.pos,le_rfl⟩)
  have hx : k*N-1+1 ∣ Nat.lcmUpto k := by
    rw [hy]
    exact (Nat.dvd_div_iff_mul_dvd hl).mp (PowerNeighbors.predecessor_dvd hk hn ht)
  have hu : k*N-1+k+1 = k * n^n := by
    rw [Nat.add_right_comm, hy, ← Nat.mul_succ, show N.succ = n^n by unfold N; omega]
  have hm := shift_eq (c := p^a) hk.pos hx (fun r => by
    rw [hu]; exact power_iff hk hn hp hpk he ho r)
  rw [hy] at hm
  refine ⟨(DerivativeMass.scale_lcm _ _ hk.pos).trans hm.symm, ?_,
    (IntervalTransfer.step_ratio hk.pos (show 0 < N by omega)).2⟩
  change k*N+k < p^a * (k*N-1+1)
  rw [hy]
  have hc : 2 ≤ p^a := hp.two_le.trans (Nat.le_self_pow ha.ne' _)
  have hh := Nat.mul_le_mul_left k hN
  exact lt_of_lt_of_le (show k*N+k < 2*(k*N) by omega) (Nat.mul_le_mul_right _ hc)

end Erdos677.Stride
