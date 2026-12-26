module

public import LeanSmallProblems.Erdos677.ExponentialDeficit
public import LeanSmallProblems.Erdos677.RepeatBase
public import LeanSmallProblems.Erdos677.BlockRatio
public import LeanSmallProblems.Erdos677.DirectionLayers

/-!
# 方向二项式的精确扣除

先求各方向实际超出公共底层的部分。总扣除量可分成两项，一项来自不同方向
重复使用同一个素数幂，另一项整除底层。两项可以有共同素因子。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset Period

variable {m n k h s t B E : ℕ} {S : Finset (ℕ × ℕ)}

def discount (m n k h : ℕ) (S : Finset (ℕ × ℕ)) : ℕ :=
  ∏ z ∈ S, (factor m n k h z).gcd (credit m n k h z)

def overlap (m n k h : ℕ) (S : Finset (ℕ × ℕ)) : ℕ :=
  ∏ r ∈ Ioc 1 #S, RepeatBase.level S (factor m n k h) r

def residual (m n k h : ℕ) (S : Finset (ℕ × ℕ)) : ℕ :=
  Nat.lcmUpto h * S.lcm (factor m n k h) / sieve m n k h S

theorem discount_pos (m n k h : ℕ) (S : Finset (ℕ × ℕ)) :
    0 < discount m n k h S :=
  prod_pos fun z _ ↦ Nat.gcd_pos_of_pos_left _ (factor_pos _ _ _ _ z)

theorem repeat_dvd (hs : S ⊆ pairs m n k h s t) :
    RepeatBase.R S (factor m n k h) ∣ Nat.lcmUpto (k - 1) := by
  rw [RepeatBase.R_dvd_iff]
  intro z hz w hw hne
  apply dvd_trans _ (block_gcd (hs hz) (hs hw) hne)
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (factor_dvd_block _ _ _ _ _))
    ((Nat.gcd_dvd_right _ _).trans (factor_dvd_block _ _ _ _ _))

theorem period_dvd_discount (hh : k ≤ h) :
    (∏ z ∈ S, coef (low m n h z) 0 (high m n k z - low m n h z)) ∣
      discount m n k h S := by
  apply prod_dvd_prod_of_dvd
  intro z _
  have ha := coef_dvd_saving ((width m n k h z).trans hh) (low m n h z)
  unfold factor credit
  rcases le_total (low m n h z) (high m n k z) with hl | hl
  · rwa [Nat.add_sub_of_le hl] at ha
  · simpa only [Nat.sub_eq_zero_of_le hl, Nat.choose_zero_right] using ha

theorem discount_exact (hh : k ≤ h) (hs : S ⊆ pairs m n k h s t) :
    discount m n k h S * sieve m n k h S =
      Nat.lcmUpto h * ∏ z ∈ S, factor m n k h z := by
  rw [sieve_eq_prod hh hs,mul_left_comm]
  congr 1
  unfold discount
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro z _
  rw [layer,block_ratio hh,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem residual_exact (hh : k ≤ h) :
    sieve m n k h S * residual m n k h S = Nat.lcmUpto h * S.lcm (factor m n k h) :=
  Nat.mul_div_cancel' (sieve_dvd hh)

/-- 由底层与二项式最小公倍数分别整除筛值，同时控制剩余扣除量。 -/
theorem residual_dvd (hh : k ≤ h) :
    residual m n k h S ∣ (Nat.lcmUpto h).gcd (S.lcm (factor m n k h)) := by
  have hd : S.lcm (factor m n k h) ∣ sieve m n k h S := by
    apply Finset.lcm_dvd
    intro z hz
    exact (factor_dvd_block _ _ _ _ _).trans
      ((Finset.dvd_lcm hz).trans (Nat.dvd_lcm_right _ _))
  have hp : 0 < S.lcm (factor m n k h) :=
    Nat.pos_of_dvd_of_pos hd (sieve_pos _ _ _ _ _)
  apply Nat.dvd_gcd
  · apply Nat.dvd_of_mul_dvd_mul_right hp
    rw [← residual_exact hh,mul_comm (residual _ _ _ _ _)]
    exact Nat.mul_dvd_mul_right hd _
  · apply Nat.dvd_of_mul_dvd_mul_left (Nat.lcmUpto_pos h)
    rw [← residual_exact hh]
    exact Nat.mul_dvd_mul_right (Nat.dvd_lcm_left _ _) _

theorem discount_split (hh : k ≤ h) (hs : S ⊆ pairs m n k h s t) :
    discount m n k h S = residual m n k h S * overlap m n k h S := by
  apply Nat.eq_of_mul_eq_mul_left (sieve_pos m n k h S)
  rw [mul_comm _ (discount _ _ _ _ _),discount_exact hh hs,← mul_assoc,
    residual_exact hh,mul_assoc]
  exact congrArg (Nat.lcmUpto h * ·)
    (RepeatBase.lcm_loss S (factor m n k h) (fun z _ ↦ factor_pos m n k h z)).symm

theorem all_sieve (m n k h : ℕ) :
    sieve m n k h (pairs m n k h 0 1) = (Nat.lcmUpto h).lcm (common m n k) := by
  rw [exact_sieve]
  have hn : Exclusive.aligned m n k 0 1 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have := (mem_Ioc.mp (mem_product.mp hz).1).1
    simp only [one_mul,zero_mul] at he
    omega
  rw [Exclusive.N,hn,sdiff_empty,Packets.grid, MatrixLaw.rectangle m n
    (Subset.refl _) (Subset.refl _),MatrixLaw.full,MatrixLaw.full]
  rfl

theorem common_eq_sieve (m n k : ℕ) :
    common m n k = sieve m n k k (pairs m n k k 0 1) := by
  rw [all_sieve]
  exact (Nat.lcm_eq_right (Nat.dvd_gcd (Signal.base_dvd m k) (Signal.base_dvd n k))).symm

/-- 任意截断高度。即使底层包含两区间未共享的层，取交后仍是等式。 -/
theorem common_exact (hh : k ≤ h) :
    discount m n k h (pairs m n k h 0 1) * common m n k =
      (Nat.lcmUpto h).gcd (common m n k) * ∏ z ∈ pairs m n k h 0 1, factor m n k h z := by
  have he := discount_exact hh (Subset.refl (pairs m n k h 0 1))
  rw [all_sieve] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.lcmUpto_pos h)
  calc
    _ = discount m n k h (pairs m n k h 0 1) * (Nat.lcmUpto h * common m n k) := by ring
    _ = _ := by
      rw [← Nat.gcd_mul_lcm (Nat.lcmUpto h) (common m n k),mul_left_comm,he,mul_left_comm]

theorem common_discount (m n k : ℕ) :
    discount m n k k (pairs m n k k 0 1) * common m n k =
      Nat.lcmUpto k * ∏ z ∈ pairs m n k k 0 1, factor m n k k z := by
  rw [common_eq_sieve]
  exact discount_exact le_rfl (Subset.refl _)

theorem gap_cost (hk : 0 < k) (hh : k ≤ h) (hm : n + k ≤ m) (hB : m + k ≤ B * k) :
    discount m n k h (pairs m n k h 0 1) * (m + 1) ^ k ≤
      k ^ k * gap m n k * (Nat.lcmUpto h * (3 * B) ^ (∑ z ∈ pairs m n k h 0 1, cost k z)) := by
  have he : common m n k * gap m n k = lcmInterval m k :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hl := lower m hk
  rw [← he] at hl
  apply (Nat.mul_le_mul_left _ hl).trans
  rw [show ∀ a b c d : ℕ, a * (b * (c * d)) = b * d * (a * c) from by intros; ring,
    common_exact hh]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.gcd_le_left _ (Nat.lcmUpto_pos h))
    (product_bound hk hB (fun _ hz ↦ valid_pair hm hz)))

theorem gap_exceeds (hk : 0 < k) (hh : k ≤ h) (hm : n + k ≤ m) (hB : m + k ≤ B * k)
    (he : k ^ k * E * (Nat.lcmUpto h * (3 * B) ^ (∑ z ∈ pairs m n k h 0 1, cost k z)) <
      discount m n k h (pairs m n k h 0 1) * (m + 1) ^ k) : E < gap m n k := by
  by_contra! hle
  exact (he.trans_le (gap_cost hk hh hm hB)).not_ge
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle))

end Erdos677.Alignment.Sieve
