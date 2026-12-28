module

public import LeanSmallProblems.Erdos677.PeakJet

/-!
# 逐格变阶检验与不相等时的通过上限

所有子模数按格相乘。同一格内重复的观测仍应取最小公倍数。
-/

@[expose] public section
namespace Erdos677.PeakFamily
open Finset PeakUnit PeakJet Packets Alignment.Sieve Period Auxiliary
open scoped Nat

variable {m n k h H : ℕ} {S T C : Finset (ℕ × ℕ)}
  {e t : ℕ × ℕ → ℕ}

def passes (m n k : ℕ) (S : Finset (ℕ × ℕ)) (e t : ℕ × ℕ → ℕ) :=
  ∀ z ∈ S, digit m n k z.1 z.2 (e z) ≡ digit n m k z.2 z.1 (e z) [ZMOD (t z : ℤ)]

theorem passes_iff (hs : S ⊆ grid k) (ht : ∀ z ∈ S, t z ∣ packet m n k z ^ e z) :
    passes m n k S e t ↔ (∏ z ∈ S, t z) ∣ defect m n k := by
  have he : ∀ z ∈ S, digit m n k z.1 z.2 (e z) ≡ digit n m k z.2 z.1 (e z)
      [ZMOD (t z : ℤ)] ↔ t z ∣ defect m n k := by
    intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp (hs hz)
    exact digit_iff hi hj (ht z hz)
  constructor
  · intro hp
    refine prod_dvd_of_isRelPrime ?_ (fun z hz ↦ (he z hz).mp (hp z hz))
    intro z hz w hw hne
    apply Nat.coprime_iff_isRelPrime.mp
    exact Nat.Coprime.of_dvd_left (ht z hz) (Nat.Coprime.of_dvd_right (ht w hw)
      (((Packets.coprime m n le_rfl (hs hz) (hs hw) hne).pow_left _).pow_right _))
  · exact fun hd z hz ↦ (he z hz).mpr ((dvd_prod_of_mem t hz).trans hd)

/-- 可以和已有的任意删格、共同尺度、正反窗口、素数精度表合并。 -/
theorem joint {I : Finset Query} (hm : n + k < m)
    (hs : S ⊆ grid k) (ht : ∀ z ∈ S, t z ∣ packet m n k z ^ e z)
    (hc : C ⊆ grid k) (hi : ∀ i ∈ I, i.valid k) (hf : ∀ z ∈ T, z.1.Prime ∧ 0 < z.2) :
    passes m n k S e t ∧ JointHeight.passes m n k C I T ↔
      (∏ z ∈ S, t z).lcm (JointHeight.precision m n k C I T) ∣ defect m n k := by
  rw [passes_iff hs ht, JointHeight.passes_iff hm hc hi hf, Nat.lcm_dvd_iff]
  rfl

theorem exact (hs : S ⊆ grid k) (ht : ∀ z ∈ S, t z ∣ packet m n k z ^ e z) :
    passes m n k S e t ↔
      common m n k * (∏ z ∈ S, t z) ∣ Nat.dist (lcmInterval m k) (lcmInterval n k) := by
  have hp : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have he : Nat.dist (lcmInterval m k) (lcmInterval n k) = common m n k * defect m n k := by
    have hn := gap_recover n m k
    rw [common, Nat.gcd_comm, ← common] at hn
    rw [defect, ← Nat.dist_mul_left, gap_recover, hn]
  rw [passes_iff hs ht, he, Nat.mul_dvd_mul_iff_left hp]

theorem budget (hs : S ⊆ grid k) (ht : ∀ z ∈ S, t z ∣ packet m n k z ^ e z)
    (hne : lcmInterval m k ≠ lcmInterval n k) (hp : passes m n k S e t) :
    common m n k * (∏ z ∈ S, t z) ≤ Nat.dist (lcmInterval m k) (lcmInterval n k) := by
  apply Nat.le_of_dvd _ ((exact hs ht).mp hp)
  have := lcmInterval_pos m k
  have := lcmInterval_pos n k
  unfold Nat.dist
  omega

theorem small_budget (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ H * ((k - 1)! * common m n k))
    (hs : S ⊆ grid k) (ht : ∀ z ∈ S, t z ∣ packet m n k z ^ e z)
    (hne : lcmInterval m k ≠ lcmInterval n k) (hp : passes m n k S e t) :
    k * (∏ z ∈ S, t z) < H * Nat.lcmUpto k := by
  by_contra! he
  have h₀ : defect m n k ≠ 0 := mt HeightProbe.dist_zero_iff.mp hne
  exact (Nat.not_le_of_gt (HeightProbe.dist_lt hk hm ha he))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) ((passes_iff hs ht).mp hp))

theorem proper (hk : 0 < k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hne : lcmInterval m k ≠ lcmInterval n k)
    (hs : S ⊆ grid k) (ht : ∀ z ∈ S, t z ∣ packet m n k z ^ e z) (hp : passes m n k S e t) :
    k * (∏ z ∈ S, t z) < Nat.lcmUpto k := by
  have ha : prodI m k ≤ 1 * ((k - 1)! * common m n k) := by
    rw [one_mul, common, Nat.gcd_eq_left hd, ← prod_Ioc_eq_prodI]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _))
      (prod_dvd_factorial_mul_lcmInterval' hk m)
  simpa using small_budget hk hm ha hs ht hne hp

theorem total (m n k : ℕ) :
    Nat.lcmUpto k * (∏ z ∈ grid k, packet m n k z) = common m n k := by
  have h := MatrixLaw.mass_rect m n (Subset.refl (Ioc 0 k)) (Subset.refl (Ioc 0 k))
  have hd : Nat.lcmUpto k ∣ common m n k :=
    Nat.dvd_gcd (Signal.base_dvd _ _) (Signal.base_dvd _ _)
  rw [MatrixLaw.full, MatrixLaw.full, ← common, Readout.outside, Nat.gcd_eq_right hd] at h
  rw [grid, ← Overlap.mass, h, Nat.mul_div_cancel' hd]

def allAt (m n k h : ℕ) := passes m n k (grid k) (fun _ ↦ h) (fun z ↦ packet m n k z ^ h)

theorem power_iff :
    allAt m n k h ↔
      common m n k ^ (h + 1) ∣
        Nat.lcmUpto k ^ h * Nat.dist (lcmInterval m k) (lcmInterval n k) := by
  have he : ∀ z ∈ grid k, packet m n k z ^ h ∣ packet m n k z ^ h := fun _ _ ↦ dvd_rfl
  rw [allAt, exact (e := fun _ ↦ h) (t := fun z ↦ packet m n k z ^ h) (Subset.refl _) he,
    prod_pow, pow_succ', ← Nat.mul_dvd_mul_iff_left (pow_pos (Nat.lcmUpto_pos k) h)
      (b := common m n k * _), mul_left_comm, ← mul_pow, total]

end Erdos677.PeakFamily
