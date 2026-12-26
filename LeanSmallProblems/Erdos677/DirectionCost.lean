module

public import LeanSmallProblems.Erdos677.FareyCost
public import LeanSmallProblems.Erdos677.DirectionSieve
public import LeanSmallProblems.Erdos677.BinomialRate

/-!
# 方向区间的联合高度界

用相邻分数的间距估计全部二项式的总指数，无须逐一统计可能的分数。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset
open scoped Nat

variable {m n k h s t B : ℕ} {z : ℕ × ℕ} {S : Finset (ℕ × ℕ)}

theorem valid_pair (hm : n + k ≤ m) (hz : z ∈ pairs m n k h s t) :
    Valid m n k h z := by
  obtain ⟨u,v⟩ := z
  obtain ⟨hu,hv,hc,_,d,hh,hx,hy⟩ := mem_pairs.mp hz
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  have hl : v < u := Nat.lt_of_mul_lt_mul_right (by omega : v*d < u*d)
  refine ⟨by simp; omega,hc,?_,?_,?_⟩
  · change h*u ≤ m+k
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hh.le).trans hx₂
  · change n*u ≤ (m+k)*v
    exact (Nat.mul_le_mul_right u hy₁.le).trans
      ((show v*d*u = u*d*v by ring).le.trans (Nat.mul_le_mul_right v hx₂))
  · change (m+k)*v ≤ (n+2*k)*u
    calc
      _ ≤ (u*d+k)*v := Nat.mul_le_mul_right _ (Nat.add_le_add_right hx₁.le _)
      _ = v*d*u+k*v := by ring
      _ ≤ (n+k)*u+k*u := Nat.add_le_add (Nat.mul_le_mul_right _ hy₂)
        (Nat.mul_le_mul_left _ hl.le)
      _ = _ := by ring

theorem cost_width (hu : 0 < z.1) :
    high m n k z - low m n h z ≤ cost k z := by
  have h₁ : m < (low m n h z + 1)*z.1 := by
    rw [← Nat.div_lt_iff_lt_mul hu]
    unfold low
    omega
  have h₂ : high m n k z * z.1 ≤ m+k := (Nat.le_div_iff_mul_le hu).mp (min_le_left _ _)
  unfold cost
  by_contra! hn
  have hn0 := Nat.zero_le ((k-1)/z.1)
  have hl := Nat.mul_le_mul_right z.1
    (show (low m n h z + 1) + ((k-1)/z.1+1) ≤ high m n k z by omega)
  have ht : k-1 < ((k-1)/z.1+1)*z.1 := (Nat.div_lt_iff_lt_mul hu).mp (by omega)
  rw [add_mul] at hl
  omega

theorem cost_factor (hk : 0 < k) (hu : 0 < z.1) (hB : m + k ≤ B * k) :
    factor m n k h z ≤ (3 * B) ^ cost k z := by
  have hb : 1 ≤ B := by by_contra! h; rw [show B = 0 by omega,zero_mul] at hB; omega
  apply binomial_rate (cost_width hu) _ hb
  have hj : k-1 < cost k z * z.1 := (Nat.div_lt_iff_lt_mul hu).mp (by unfold cost; omega)
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact ((Nat.le_div_iff_mul_le hu).mp (min_le_left ((m+k)/z.1) ((n+k)/z.2))).trans
    (hB.trans (Nat.mul_le_mul_left _ (by omega)))

theorem budget (hk : 8 ≤ k) (hh : 16 * k ≤ h) (hm : 32 * (m + k) ≤ h ^ 2)
    (hs : ∀ z ∈ S, Valid m n k h z) : 4 * (∑ z ∈ S, cost k z) ≤ 3 * k := by
  have h₁ := total_cost (by omega : 0 < k) hs
  have h₂ : 16 * (k*h) ≤ h^2 := by nlinarith only [Nat.mul_le_mul_right h hh]
  have h₃ : 32*(k*h+(m+k)) ≤ 3*h^2 := by omega
  have h₄ := Nat.mul_le_mul_left k h₃
  have h₅ := Nat.mul_le_mul_right (h^2) hk
  have hh' : 0 < h := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*h^2 by positivity)
  linarith only [h₁,h₄,h₅]

/-- 任意方向子族的乘积上界。 -/
theorem product_bound (hk : 0 < k) (hB : m + k ≤ B * k)
    (hs : ∀ z ∈ S, Valid m n k h z) :
    (∏ z ∈ S, factor m n k h z) ≤ (3 * B) ^ (∑ z ∈ S, cost k z) := by
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro z hz
  apply cost_factor hk _ hB
  have := (hs z hz).two
  omega

/-- 计入所有方向。假设只用从右到左的单向整除。 -/
theorem joint_bound (hk : 0 < k) (hh : k ≤ h) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hB : m + k ≤ B * k) :
    (m+1)^k ≤ k^k * (4^h * (3*B)^(∑ z ∈ pairs m n k h 0 1, cost k z)) := by
  have hu := upper (m := m) (S := pairs m n k h 0 1) hh hd
    (fun u v d h₁ h₂ hc h₃ hx hy ↦ mem_pairs.mpr
      ⟨h₁,h₂,hc,by simpa using h₁.ne',d,h₃,hx,hy⟩)
  have hx := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos m k))
    (prod_dvd_factorial_mul_lcmInterval' hk m)
  rw [prod_Ioc_eq_prodI] at hx
  apply ((pow_le_prodI m k).trans hx).trans
  exact Nat.mul_le_mul ((Nat.factorial_le (Nat.sub_le k 1)).trans k.factorial_le_pow)
    (hu.trans (Nat.mul_le_mul_left _ (product_bound hk hB (fun _ hz ↦ valid_pair hm hz))))

end Erdos677.Alignment.Sieve
