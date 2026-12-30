module

public import LeanSmallProblems.Erdos677.Signal
public import LeanSmallProblems.Erdos677.PowerNeighbors

/-!
# 高层素数幂的原位命中和移位命中

对两个区间的公共幂，区分同一整数及两个不同整数。
同时处理交叠、相邻和分离三种位置。
-/

@[expose] public section
namespace Erdos677.IntervalTransfer
open Finset

variable {x y k : ℕ}

/-- 共用位置与非零距离覆盖所有公共素数幂。 -/
theorem common_dvd_core_lcm (hxy : x ≤ y) (k : ℕ) :
    Nat.gcd (lcmInterval x k) (lcmInterval y k) ∣
      Nat.lcm (lcmInterval y (x + k - y)) (Nat.lcmUpto (y - x + k - 1)) := by
  have hg := Nat.gcd_pos_of_pos_left (lcmInterval y k) (lcmInterval_pos x k)
  have hl := Nat.lcm_pos (lcmInterval_pos y (x+k-y)) (Nat.lcmUpto_pos (y-x+k-1))
  rw [← Nat.factorization_prime_le_iff_dvd hg.ne' hl.ne']
  intro p hp
  let a := (Nat.gcd (lcmInterval x k) (lcmInterval y k)).factorization p
  change a ≤ _
  rcases Nat.eq_zero_or_pos a with ha | ha
  · omega
  have hd : p ^ a ∣ Nat.gcd (lcmInterval x k) (lcmInterval y k) := Nat.ordProj_dvd _ _
  obtain ⟨i, hi, hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha
    (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j, hj, hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha
    (hd.trans (Nat.gcd_dvd_right _ _))
  simp only [mem_Ioc] at hi hj
  apply (hp.pow_dvd_iff_le_factorization hl.ne').mp
  rcases lt_trichotomy i j with hij | hij | hij
  · apply dvd_trans _ (Nat.dvd_lcm_right _ _)
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact (Nat.dvd_sub hj' hi').trans (dvd_lcmInterval (by omega) (by omega))
  · exact (hi'.trans (dvd_lcmInterval (by omega) (by omega))).trans
      (Nat.dvd_lcm_left _ _)
  · apply dvd_trans _ (Nat.dvd_lcm_right _ _)
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact (Nat.dvd_sub hi' hj').trans (dvd_lcmInterval (by omega) (by omega))

/-- 窗口只移动一位，两个端点必须都能由低层供给。 -/
theorem step_iff (x k : ℕ) (hk : 0 < k) : lcmInterval x k = lcmInterval (x+1) k ↔
    x + 1 ∣ Nat.lcmUpto k ∧ x + 1 + k ∣ Nat.lcmUpto k := by
  constructor
  · intro he
    have outside : ∀ t, 0 < t → t ∣ lcmInterval x k → t ∣ lcmInterval (x+1) k →
        (t = x+1 ∨ t = x+1+k) → t ∣ Nat.lcmUpto k := by
      intro t ht hu hv hor
      rw [← lcmInterval_zero_eq_lcmUpto]
      rw [← Nat.factorization_prime_le_iff_dvd ht.ne' (lcmInterval_pos _ _).ne']
      intro p hp
      rcases Nat.eq_zero_or_pos (t.factorization p) with ha | ha
      · omega
      have hd : p ^ (t.factorization p) ∣ t := Nat.ordProj_dvd _ _
      apply (hp.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne').mp
      rcases hor with h | h
      · obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha (hd.trans hv)
        simp only [mem_Ioc] at hj
        exact (Nat.dvd_sub hj' hd).trans (dvd_lcmInterval (by omega) (by omega))
      · obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha (hd.trans hu)
        simp only [mem_Ioc] at hi
        exact (Nat.dvd_sub hd hi').trans (dvd_lcmInterval (by omega) (by omega))
    have hu : x+1 ∣ lcmInterval x k := dvd_lcmInterval (by omega) (by omega)
    have hv : x+1+k ∣ lcmInterval (x+1) k := dvd_lcmInterval (by omega) (by omega)
    exact ⟨outside _ (by omega) hu (he ▸ hu) (.inl rfl),
      outside _ (by omega) (he.symm ▸ hv) hv (.inr rfl)⟩
  · rintro ⟨hu,hv⟩
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i hi
      simp only [mem_Ioc] at hi
      change i ∣ _
      by_cases h : i = x+1
      · subst i
        exact hu.trans (Signal.base_dvd _ _)
      exact dvd_lcmInterval (by omega) (by omega)
    · apply Finset.lcm_dvd
      intro i hi
      simp only [mem_Ioc] at hi
      change i ∣ _
      by_cases h : i = x+1+k
      · subst i
        exact hv.trans (Signal.base_dvd _ _)
      exact dvd_lcmInterval (by omega) (by omega)

theorem prod_step (x k : ℕ) : (x+1) * prodI (x+1) k = (x+1+k) * prodI x k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    rw [prodI, prodI, mul_left_comm, ih]
    ring

/-- y=kN 时，预算精确等价于相邻两段同值，同时有指定的乘积比。 -/
theorem step_ratio {N : ℕ} (hk : 0 < k) (hn : 0 < N) :
    (N * (N+1) ∣ Nat.lcmUpto k / k ↔
      lcmInterval (k*N-1) k = lcmInterval (k*N) k) ∧
    N * prodI (k*N) k = (N+1) * prodI (k*N-1) k := by
  have he : k*N-1+1 = k*N := Nat.sub_add_cancel (Nat.mul_pos hk hn)
  have hb : k ∣ Nat.lcmUpto k := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact dvd_lcmInterval hk (by omega)
  have hc : N.Coprime (N+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  constructor
  · have h := step_iff (k*N-1) k (by omega)
    rw [he, ← Nat.lcm_dvd_iff, show k*N+k = k*(N+1) by ring,
        Nat.lcm_mul_left, hc.lcm_eq_mul] at h
    exact (Nat.dvd_div_iff_mul_dvd hb).trans h.symm
  · have h := prod_step (k*N-1) k
    rw [he, show k*N+k = k*(N+1) by ring, mul_assoc, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left hk h


/-- 分圆构造产生真实同值窗口，并同时实现指定的乘积比。 -/
theorem cyclotomic_pair {n : ℕ} (hk : k.Prime) (hn : 2 ≤ n) (hs : Squarefree n)
    (hp : ∀ p ∈ n.primeFactors, p ^ n < k) (ht : (n + 1) ^ n.totient < k) :
    let N := n ^ n - 1
    lcmInterval (k*N-1) k = lcmInterval (k*N) k ∧
      N * prodI (k*N) k = (N+1) * prodI (k*N-1) k := by
  have hpow := Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 1 ≤ n)
  rw [pow_one] at hpow
  have h := step_ratio (N := n^n-1) hk.pos (by omega)
  exact ⟨h.1.mp (PowerNeighbors.neighbors hk hn hs hp ht), h.2⟩

/-- 如有不交同值对，可在两段之间收缩到两侧向内一步都改变值。
    使用相邻两段的已证排除，绝不调用一般猜想。 -/
theorem inward_endpoints (hk : 0 < k) (hxy : x + k ≤ y)
    (h : lcmInterval x k = lcmInterval y k) :
    ∃ u v : ℕ, x ≤ u ∧ v+1 ≤ y ∧ u+k ≤ v ∧
      lcmInterval u k = lcmInterval x k ∧ lcmInterval (v+1) k = lcmInterval x k ∧
      (¬ (u+1 ∣ Nat.lcmUpto k ∧ u+1+k ∣ Nat.lcmUpto k)) ∧
      (¬ (v+1 ∣ Nat.lcmUpto k ∧ v+1+k ∣ Nat.lcmUpto k)) := by
  let S : ℕ → Prop := fun d => ∃ a b, x ≤ a ∧ b ≤ y ∧ a+k ≤ b ∧ b-a = d ∧
    lcmInterval a k = lcmInterval x k ∧ lcmInterval b k = lcmInterval x k
  classical
  have hex : ∃ d, S d := ⟨y-x,x,y,le_rfl,le_rfl,hxy,rfl,rfl,h.symm⟩
  obtain ⟨a,b,ha,hb,hab,hd,hu,hv⟩ := Nat.find_spec hex
  have hlt : a+k < b := by
    refine lt_of_le_of_ne hab fun e => erdos_677_boundary k hk a ?_
    rw [e,hv,hu]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  refine ⟨a,v,ha,hb,by omega,hu,hv,?_,?_⟩
  · intro hz
    have hg := (step_iff a k hk).mpr hz
    have hs : S (v+1-(a+1)) := ⟨a+1,v+1,by omega,hb,by omega,rfl,hg.symm.trans hu,hv⟩
    exact Nat.find_min hex (by omega) hs
  · intro hz
    have hg := (step_iff v k hk).mpr hz
    have hs : S (v-a) := ⟨a,v,ha,by omega,by omega,rfl,hu,hg.trans hv⟩
    exact Nat.find_min hex (by omega) hs

end Erdos677.IntervalTransfer
