module

public import LeanSmallProblems.Erdos677.LeadStop
public import LeanSmallProblems.Erdos677.GapDet

/-!
# 全表去掉所有小素数后的一阶判别

B 是小素数部分的一个显式上界。这里验证三种上界、数值门槛和使用
门槛的判别。笔记中统一证明门槛的实数估计没有作为 Lean 公理引入。
-/

@[expose] public section
namespace Erdos677.LeadRough
open Finset RoughGrid Period PeakUnit
open Alignment.Sieve hiding low
open scoped Nat

variable {m n k N p B J C D : ℕ}

lemma log_sqrt (hN : 0 < N) (hp : p.Prime) :
    p.log N / 2 ≤ p.log N.sqrt := by
  apply Nat.le_log_of_pow_le hp.one_lt
  apply Nat.le_sqrt.mpr
  rw [← sq,← pow_mul]
  exact Nat.pow_le_of_le_log hN.ne' (by omega)

lemma log_mid (hk : 4 ≤ k) (hN : 0 < N) (he : N ≤ 3 * k) (hp : p.Prime) (h : p ≤ k) :
    p.log N ≤ p.log k + p.log N.sqrt := by
  have ht : 3 ≤ p ^ p.log k := by
    by_cases h2 : p = 2
    · subst p
      have hl : 2 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
      exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hl)
    have hl := Nat.log_pos hp.one_lt h
    exact le_trans (show 3 ≤ p ^ 1 by rw [pow_one]; have := hp.two_le; omega)
      (Nat.pow_le_pow_right hp.pos hl)
  have hb : N < p ^ (p.log k + (p.log k + 1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt he (lt_of_le_of_lt (Nat.mul_le_mul_right _ ht)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self hp.one_lt _) (by omega)))
  have := Nat.log_lt_of_lt_pow hN.ne' hb
  have := log_sqrt hN hp
  omega

lemma log_all (hk : 0 < k) (hN : 0 < N) (hp : p.Prime) (h : p ≤ k) :
    p.log N ≤ p.log k + p.log N.sqrt + p.log (N / k) := by
  have hu := Nat.log_pos hp.one_lt h
  have hh := log_sqrt hN hp
  by_cases ht : p.log N < 2 * p.log k
  · omega
  have hb : k ≤ p ^ (2 * p.log k) := (Nat.lt_pow_succ_log_self hp.one_lt k).le.trans
    (Nat.pow_le_pow_right hp.pos (by omega))
  have he : p.log N - 2 * p.log k ≤ p.log (N / k) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    rw [Nat.le_div_iff_mul_le hk]
    apply (Nat.mul_le_mul_left _ hb).trans
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
    exact Nat.pow_log_le_self p hN.ne'
  omega

theorem small_primes {g : ℕ} (hg : 0 < g) :
    (low k g).primeFactors ⊆ Nat.primesLE k := by
  rw [← Nat.primeFactors_lcmUpto]
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,Nat.lcmUpto_ne_zero _⟩
  by_contra hn
  exact hp.coprime_iff_not_dvd.mp ((spec k hg).2.1 _ (hp.coprime_iff_not_dvd.mpr hn)) hd

lemma small_dvd {g : ℕ} (hg : 0 < g) (hd : g ∣ Nat.lcmUpto N)
    (hb : 0 < B) (hc : ∀ p : ℕ, p.Prime → p ≤ k → p.log N ≤ B.factorization p) :
    low k g ∣ B := by
  have hx : low k g ∣ Nat.lcmUpto N :=
    dvd_trans ((dvd_mul_right _ _).trans (spec k hg).1.symm.dvd) hd
  have ht := Nat.pos_of_dvd_of_pos hx (Nat.lcmUpto_pos _)
  rw [← Nat.factorization_prime_le_iff_dvd ht.ne' hb.ne']
  intro p hp
  by_cases hm : p ∈ (low k g).primeFactors
  · have hi := Nat.le_of_mem_primesLE (small_primes hg hm)
    have hl := (Nat.factorization_prime_le_iff_dvd ht.ne' (Nat.lcmUpto_ne_zero N)).mpr hx p hp
    rw [Nat.factorization_lcmUpto N hp] at hl
    exact hl.trans (hc p hp hi)
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hm
  simp [hm]

theorem middle {g : ℕ} (hg : 0 < g) (hd : g ∣ Nat.lcmUpto N)
    (hk : 4 ≤ k) (hN : 0 < N) (he : N ≤ 3 * k) :
    low k g ∣ Nat.lcmUpto k * Nat.lcmUpto N.sqrt := by
  apply small_dvd hg hd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.lcmUpto_pos _))
  intro p hp h
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _),Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp]
  exact log_mid hk hN he hp h

theorem general {g : ℕ} (hg : 0 < g) (hd : g ∣ Nat.lcmUpto N)
    (hk : 0 < k) (hN : 0 < N) :
    low k g ∣ Nat.lcmUpto k * Nat.lcmUpto N.sqrt * Nat.lcmUpto (N / k) := by
  apply small_dvd hg hd (Nat.mul_pos
    (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.lcmUpto_pos _)) (Nat.lcmUpto_pos _))
  intro p hp h
  rw [Nat.factorization_mul (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _))
    (Nat.lcmUpto_ne_zero _),Finsupp.add_apply,
    Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _),Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp]
  exact log_all hk hN hp h

theorem count {g : ℕ} (hg : 0 < g) (hd : g ∣ Nat.lcmUpto N) (hN : 0 < N) :
    low k g ≤ N ^ (Nat.primesLE k).card := by
  have hx : low k g ∣ Nat.lcmUpto N :=
    dvd_trans ((dvd_mul_right _ _).trans (spec k hg).1.symm.dvd) hd
  have ht := Nat.pos_of_dvd_of_pos hx (Nat.lcmUpto_pos _)
  calc
    _ = ∏ p ∈ (low k g).primeFactors, p ^ (low k g).factorization p :=
      (Nat.prod_primeFactors_pow_factorization ht.ne')
    _ ≤ ∏ _p ∈ (low k g).primeFactors, N := by
      apply Finset.prod_le_prod
      intro p hp
      have h := (Nat.factorization_prime_le_iff_dvd ht.ne' (Nat.lcmUpto_ne_zero N)).mpr hx p
        (Nat.prime_of_mem_primeFactors hp)
      rw [Nat.factorization_lcmUpto N (Nat.prime_of_mem_primeFactors hp)] at h
      exact Nat.pow_le_of_le_log hN.ne' h
    _ ≤ _ := by
      rw [prod_const]
      exact Nat.pow_le_pow_right hN (card_le_card (small_primes hg))


/-- 计算门槛只需给出 G 的小素数部分的上界。 -/
theorem threshold (hk : 0 < k) (ha : prodI m k ≤ (k - 1)! * common m n k)
    (hl : low k (common m n k) ≤ B)
    (hb : Nat.lcmUpto k * B ≤ k * (k * (m + k).choose k)) :
    Nat.lcmUpto k ≤ k * rough k (common m n k) := by
  have hg : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have ht := (spec k hg).1
  have h0 : 0 < low k (common m n k) := Nat.pos_of_mul_pos_right (ht ▸ hg)
  apply Nat.le_of_mul_le_mul_right _ h0
  exact (Nat.mul_le_mul_left _ hl).trans (hb.trans
    ((Nat.mul_le_mul_left _ (JetFirst.floor hk ha)).trans (by
      rw [mul_assoc,mul_comm (rough _ _),← ht])))

theorem decision (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k)
    (ht : Nat.lcmUpto k ≤ k * rough k (common m n k))
    (hj : Small k J) :
    rough k (common m n k) ∣ J * defect m n k ↔ lcmInterval m k = lcmInterval n k := by
  have hg : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have hc := hj _ (spec k hg).2.2
  constructor
  · intro hd
    have he := HeightProbe.dist_lt hk hm (D := 1) (by simpa using ha)
      (Q := rough k (common m n k)) (by simpa using ht)
    exact HeightProbe.dist_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt (hc.dvd_of_dvd_mul_left hd) he)
  intro he
  rw [show defect m n k = 0 from HeightProbe.dist_zero_iff.mpr he,mul_zero]
  exact dvd_zero _

theorem determinant (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k)
    (ht : Nat.lcmUpto k ≤ k * rough k (common m n k))
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    rough k (common m n k) ∣ Auxiliary.delta m n k C D ↔
      lcmInterval m k = lcmInterval n k := by
  rw [Auxiliary.delta_gap hp hc]
  apply decision hk hm ha ht
  intro t h
  have hs := Period.squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  exact h.of_dvd_right ((Auxiliary.gapScale_dvd m n k).trans
    (hs.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))

theorem product (m n k : ℕ) :
    rough k (common m n k) = ∏ z ∈ Packets.grid k, rough k (Packets.packet m n k z) := by
  have hg : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have hx (z) (hz : z ∈ Packets.grid k) := Packets.packet_pos m n k hz
  apply unique (spec k hg) (b := Nat.lcmUpto k *
    ∏ z ∈ Packets.grid k, low k (Packets.packet m n k z))
  refine ⟨?_, fun t ht => ?_, Nat.Coprime.prod_left fun j hj => (spec k (hx j hj)).2.2⟩
  · rw [mul_assoc,← prod_mul_distrib]
    exact (PeakFamily.total m n k).symm.trans
      (congrArg (_ * ·) (prod_congr rfl fun j hj => (spec k (hx j hj)).1))
  exact ht.mul_right (Nat.Coprime.prod_right fun j hj => (spec k (hx j hj)).2.1 t ht)


theorem prime_bound (k : ℕ) : 2 * (Nat.primesLE k).card ≤ k + 1 := by
  have h : (Nat.primesLE k).card ≤ (Ioc 0 ((k+1)/2)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p+1)/2)
    · intro p hp
      have ha := (Nat.prime_of_mem_primesLE hp).two_le
      have hb := Nat.le_of_mem_primesLE hp
      change (p + 1) / 2 ∈ Ioc 0 ((k + 1) / 2)
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    intro p hp q hq he
    change (p + 1) / 2 = (q + 1) / 2 at he
    have ha := Nat.prime_of_mem_primesLE hp
    have hb := Nat.prime_of_mem_primesLE hq
    have := ha.two_le
    have := hb.two_le
    rcases ha.eq_two_or_odd with h|h <;> rcases hb.eq_two_or_odd with g|g <;> omega
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  omega

theorem compare (hk : 0 < k) (hN : k ^ 2 ≤ N) :
    k^k * N ^ (Nat.primesLE k).card ≤ k * N^k := by
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have he : (k^k * N ^ (Nat.primesLE k).card)^2 ≤ (k * N^k)^2 := by
    calc
      _ = (k^2)^(k-1) * k^2 * N^(2 * (Nat.primesLE k).card) := by
        rw [← pow_succ,Nat.sub_add_cancel hk,mul_pow,← pow_mul,← pow_mul,← pow_mul]
        ring
      _ ≤ N^(k-1) * k^2 * N^(k+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _))
          (Nat.pow_le_pow_right hp (prime_bound _))
      _ = _ := by
        rw [mul_right_comm,← pow_add,show k-1+(k+1) = k*2 by omega,pow_mul,mul_pow,mul_comm]
  exact le_of_not_gt fun h => (not_lt_of_ge he) (Nat.pow_lt_pow_left h (by decide))

/-- 半末项至少为长度的平方时，完全不需解析估计。 -/
theorem high (hk : 4 ≤ k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k) (hh : k ^ 2 ≤ (m + k) / 2) :
    Nat.lcmUpto k ≤ k * rough k (common m n k) := by
  let N := (m + k) / 2
  have h0 : 0 < k := by omega
  have hg : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have hd := count (k := k) hg (JetFirst.half hm) (by omega)
  have hx := (spec k hg).1
  have hy : 0 < low k (common m n k) := Nat.pos_of_mul_pos_right (hx ▸ hg)
  apply Nat.le_of_mul_le_mul_right _ hy
  apply Nat.le_of_mul_le_mul_left _ (pow_pos h0 k)
  have hs := JetFirst.grow hk (by omega : k ≤ m) ha (show 2 * N ≤ m+k by omega)
  calc
    _ ≤ k^k * (4^k * N ^ (Nat.primesLE k).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (lcmUpto_le_four_pow _) hd)
    _ = 4^k * (k^k * N ^ (Nat.primesLE k).card) := by ring
    _ ≤ 4^k * (k * N^k) := Nat.mul_le_mul_left _ (compare h0 hh)
    _ = k * (4*N)^k := by rw [mul_pow]; ring
    _ ≤ k * (k^k * common m n k) := Nat.mul_le_mul_left _ hs.le
    _ = _ := by
      conv_lhs => rw [hx]
      ring

end Erdos677.LeadRough
