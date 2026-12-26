module

public import LeanSmallProblems.Erdos677.HeightProbe
public import LeanSmallProblems.Erdos677.ExponentialDeficit

/-!
# 约分后的两段最小公倍数与联合检验模数

正精度下，每次素数检验等价于指定的素数幂整除约分后两项之差。
同一素数可以多次出现，所有检验合并时取最小公倍数。
-/

@[expose] public section
namespace Erdos677.HeightProbe
open Finset Period Alignment.Sieve
open scoped Nat

variable {m n k D Q p e : ℕ} {S : Finset (ℕ × ℕ)}

private lemma left_gap (m n k : ℕ) : lcmInterval m k = common m n k * gap m n k :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

private lemma right_gap (m n k : ℕ) : lcmInterval n k = common m n k * gap n m k := by
  rw [common,Nat.gcd_comm]
  exact left_gap n m k

private lemma positive (m n k : ℕ) : 0 < gap m n k :=
  Nat.div_pos (Nat.gcd_le_left _ (lcmInterval_pos _ _))
    (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))

private lemma mod_dist {a b q : ℕ} : a ≡ b [MOD q] ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h,← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

/-- 包含零精度。保留左段约分余项的素数赋值。 -/
theorem probe_iff_dist (hp : p.Prime) :
    probe m n k p e ↔
      p ^ ((gap n m k).factorization p + e) ∣ Nat.dist (gap m n k) (gap n m k) := by
  let t := loss m k * loss n k * common m n k
  have ht : 0 < t := Nat.mul_pos (Nat.mul_pos (loss_pos _ _) (loss_pos _ _))
    (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))
  have hx : X m n k = t * gap m n k := by
    rw [X,← recover,left_gap m n k]
    unfold t
    ring
  have hy : Y m n k = t * gap n m k := by
    rw [Y,← recover,right_gap m n k]
    unfold t
    ring
  rw [probe,hx,hy,mod_dist,Nat.dist_mul_left]
  by_cases h : Nat.dist (gap m n k) (gap n m k) = 0
  · simp [h]
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero ht.ne' h),
    hp.pow_dvd_iff_le_factorization h,
    Nat.factorization_mul ht.ne' (positive n m k).ne', Nat.factorization_mul ht.ne' h,
    Finsupp.add_apply,Finsupp.add_apply]
  omega

theorem probe_dvd (hp : p.Prime) (hc : probe m n k p e) :
    p ^ e ∣ Nat.dist (gap m n k) (gap n m k) :=
  (pow_dvd_pow p (Nat.le_add_left _ _)).trans ((probe_iff_dist hp).mp hc)

/-- 正精度时，约分后互素保证被扣除的附加赋值为零。 -/
theorem probe_iff_dvd (hp : p.Prime) (he : 0 < e) :
    probe m n k p e ↔ p ^ e ∣ Nat.dist (gap m n k) (gap n m k) := by
  refine ⟨probe_dvd hp,fun hd ↦ ?_⟩
  have hc : (gap m n k).Coprime (gap n m k) := by
    rw [gap,gap,common,common,Nat.gcd_comm (lcmInterval n k)]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))
  have hu : ¬ p ∣ gap n m k := by
    intro h
    have hq := (dvd_pow_self p he.ne').trans hd
    have hv := Nat.modEq_zero_iff_dvd.mp ((mod_dist.mpr hq).trans (Nat.modEq_zero_iff_dvd.mpr h))
    have := Nat.dvd_gcd hv h
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  rwa [probe_iff_dist hp,Nat.factorization_eq_zero_of_not_dvd hu,zero_add]

theorem finite_dvd (hs : ∀ z ∈ S, z.1.Prime ∧ probe m n k z.1 z.2) :
    (S.lcm fun z ↦ z.1 ^ z.2) ∣ Nat.dist (gap m n k) (gap n m k) :=
  Finset.lcm_dvd fun z hz ↦ probe_dvd (hs z hz).1 (hs z hz).2

theorem finite_iff_dvd (hs : ∀ z ∈ S, z.1.Prime ∧ 0 < z.2) :
    (∀ z ∈ S, probe m n k z.1 z.2) ↔
      (S.lcm fun z ↦ z.1 ^ z.2) ∣ Nat.dist (gap m n k) (gap n m k) := by
  rw [Finset.lcm_dvd_iff]
  exact forall_congr' fun z ↦ forall_congr' fun hz ↦ probe_iff_dvd (hs z hz).1 (hs z hz).2

theorem dist_lt (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ D * ((k - 1)! * common m n k))
    (he : D * Nat.lcmUpto k ≤ k * Q) :
    Nat.dist (gap m n k) (gap n m k) < Q := by
  have hg : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have hn := (prodI_le_pow n k).trans ((Nat.pow_le_pow_left
    (by omega : n+k ≤ m+1) _).trans (pow_le_prodI m k))
  have := height hk hg (left_gap m n k) ha he
  have := height hk hg (right_gap m n k) (hn.trans ha) he
  have := positive m n k
  have := positive n m k
  unfold Nat.dist
  omega

theorem dist_zero_iff :
    Nat.dist (gap m n k) (gap n m k) = 0 ↔ lcmInterval m k = lcmInterval n k := by
  constructor
  · intro h
    exact (left_gap m n k).trans ((congrArg (common m n k * ·) (Nat.eq_of_dist_eq_zero h)).trans
      (right_gap m n k).symm)
  · intro h
    simp only [gap,common,h,Nat.dist_self]

end Erdos677.HeightProbe
