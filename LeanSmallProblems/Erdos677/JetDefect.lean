module

public import LeanSmallProblems.Erdos677.Signal
public import LeanSmallProblems.Erdos677.JetCost

/-!
# 任意两区间的共同部分与缺额

把单向整除改成显式保留商 V。全表乘积、系数上界和逐格首项的总量
都只需补回这个商。两区间不必有预先给定的整除关系。
-/

@[expose] public section
namespace Erdos677.JetDefect
open Finset Packets
open scoped Nat

def common (m n k : ℕ) := Nat.gcd (lcmInterval m k) (lcmInterval n k)

def defect (m n k : ℕ) := lcmInterval m k / common m n k

theorem split (m n k : ℕ) :
    defect m n k * common m n k = lcmInterval m k :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem defect_pos (m n k : ℕ) : 0 < defect m n k := by
  have hp := lcmInterval_pos m k
  rw [← split m n k] at hp
  exact Nat.pos_of_mul_pos_right hp

/-- 全表给出共同部分。补回右段缺额即可恢复该段的最小公倍数。 -/
theorem total (m n k : ℕ) :
    lcmInterval m k = defect m n k * Nat.lcmUpto k * ∏ z ∈ grid k, packet m n k z := by
  rw [mul_assoc]
  change _ = defect m n k * (Nat.lcmUpto k * Overlap.mass m n k (grid k))
  rw [Signal.full_mass]
  exact (split m n k).symm

theorem balance (m n k : ℕ) :
    defect n m k * lcmInterval m k = defect m n k * lcmInterval n k := by
  have h : common n m k = common m n k := Nat.gcd_comm _ _
  rw [← split m n k,← split n m k,h,mul_left_comm]

theorem coprime (m n k : ℕ) : (defect m n k).Coprime (defect n m k) := by
  unfold defect common
  rw [Nat.gcd_comm (lcmInterval n k)]
  exact Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))

private theorem scale {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∃ t : ℕ, 0 < t ∧ t ∣ Nat.lcmUpto k ∧
      prodI a k * t = (k - 1)! * lcmInterval a k := by
  obtain ⟨t,ht,hl,he⟩ := Cross.scale hk a
  refine ⟨t,ht,hl,?_⟩
  rw [he,prodI_eq_factorial_mul_choose,show k ! = k * (k - 1)! by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k - 1)]
  ring

/-- 两侧都显示各自的缺额。即使区间重叠，等式仍成立。 -/
theorem scaled_ratio (m n : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∣ Nat.lcmUpto k ∧ v ∣ Nat.lcmUpto k ∧
      defect n m k * u * prodI m k = defect m n k * v * prodI n k := by
  obtain ⟨u,hu,hl,h₁⟩ := scale hk m
  obtain ⟨v,hv,hr,h₂⟩ := scale hk n
  refine ⟨u,v,hu,hv,hl,hr,?_⟩
  rw [mul_assoc,mul_assoc,mul_comm u,mul_comm v,h₁,h₂,
      mul_left_comm (defect n m k),mul_left_comm (defect m n k),balance]

/-- 取 A = D T_m 和 B = V T_n。不要求两段最小公倍数相等。 -/
theorem ratio_of_lt {m n k : ℕ} (hk : 0 < k) (hm : n < m) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ B ∣ Nat.lcmUpto k * defect m n k ∧
      A * prodI m k = B * prodI n k := by
  obtain ⟨u,v,hu,hv,_,hr,he⟩ := scaled_ratio m n hk
  refine ⟨defect n m k * u,defect m n k * v,Nat.mul_pos (defect_pos _ _ _) hu,
    ?_,?_,he⟩
  · have hlt : prodI n k < prodI m k := by
      cases k with
      | zero => omega
      | succ j =>
        rw [prodI,prodI]
        have hpos : 0 < prodI n j := by
          rw [← prod_Ioc_eq_prodI]
          exact prod_Ioc_pos _ _
        exact (Nat.mul_lt_mul_of_pos_right (show n + j + 1 < m + j + 1 by omega)
          hpos).trans_le (Nat.mul_le_mul_left _ (prodI_mono hm.le j))
    by_contra! hh
    exact (Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (defect_pos m n k) hv)).not_ge
      ((Nat.mul_le_mul_right _ hh).trans_eq he)
  · rw [mul_comm (Nat.lcmUpto k)]
    exact Nat.mul_dvd_mul_left _ hr

/-- 不需要分离的支撑总量。 -/
theorem mass {k : ℕ} (m n : ℕ) (hk : 0 < k) :
    (m + 1)^k ≤ (k - 1)! * defect m n k * Nat.lcmUpto k *
      ∏ z ∈ grid k, packet m n k z := by
  have hh := Cuts.subset_bound hk (lcmInterval_pos m k) (m := m) Subset.rfl
    (fun _ hx ↦ dvd_lcmInterval (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left,total m n k,← mul_assoc,← mul_assoc] at hh
  exact hh



theorem small_ratio {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ B ∣ Nat.lcmUpto k * defect m n k ∧
      A * prodI m k = B * prodI n k := ratio_of_lt hk (by omega)

/-- 约成最简整数比后，较大系数仍满足同样的整除界。 -/
theorem reduced_ratio {m n k : ℕ} (hk : 0 < k) (hm : n < m) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ A.Coprime B ∧ B ∣ Nat.lcmUpto k * defect m n k ∧
      A * prodI m k = B * prodI n k := by
  obtain ⟨a,b,ha,hb,hv,he⟩ := ratio_of_lt hk hm
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have h₁ : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨a/g,b/g, Nat.div_pos (Nat.gcd_le_left _ ha) hg,?_,
    Nat.coprime_div_gcd_div_gcd hg,(Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)).trans hv,?_⟩
  · exact (Nat.mul_lt_mul_left hg).mp (by rwa [h₁,h₂])
  · apply Nat.eq_of_mul_eq_mul_left hg
    rwa [← mul_assoc,← mul_assoc,h₁,h₂]

/-- 首项的全表高度检验。没有单向整除时需保留右段缺额。 -/
theorem cost {m n k D B C : ℕ} (hk : 0 < k) (hc : 0 < C)
    (r : ℕ × ℕ → ℕ) (a : ℕ × ℕ → ℤ)
    (hr : ∑ z ∈ grid k, r z ≤ k * D)
    (hu : ∀ z ∈ grid k, 0 < (a z).natAbs ∧ (a z).natAbs ≤ B * C ^ r z)
    (h : ∀ z ∈ grid k, Nonempty (Jets.LocalData m n k z (r z) (a z))) :
    (m + 1)^k ≤ (k - 1)! * defect m n k * Nat.lcmUpto k * (B^(k*k) * C^(k*D)) := by
  refine (mass m n hk).trans (Nat.mul_le_mul_left _ ?_)
  have hp := prod_pos (s := grid k) fun z hz ↦ (hu z hz).1
  apply (Nat.le_of_dvd hp (Jets.region (grid k) r a h)).trans
  refine (prod_le_prod (fun z hz ↦ (hu z hz).2)).trans ?_
  rw [prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum]
  simp only [grid,card_product,Nat.card_Ioc,tsub_zero]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc hr)

end Erdos677.JetDefect
