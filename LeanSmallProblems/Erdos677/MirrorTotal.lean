module

public import LeanSmallProblems.Erdos677.MirrorCost

/-!
# 各处缺额的乘积等于两个最小公倍数之比的分子乘分母

整段真实连续性使同一侧出现两次的每个素数幂都命中另一侧。
-/

@[expose] public section
namespace Erdos677.MirrorTotal
open Finset MirrorCost RepeatBase

variable {m n k : ℕ}

def distance (a b : ℕ) := debt a b * debt b a

theorem interval (a k : ℕ) :
    (Icc 1 k).lcm (a + ·) = lcmInterval a k := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have := mem_Icc.mp hi
    exact dvd_lcmInterval (by omega) (by omega)
  · apply Finset.lcm_dvd
    intro z hz
    have := mem_Ioc.mp hz
    have h := dvd_lcm (f := (a + ·)) (show z-a ∈ Icc 1 k from mem_Icc.mpr ⟨by omega,by omega⟩)
    rwa [show a + (z-a) = id z by dsimp; omega] at h

theorem repeat_dvd (a b k : ℕ) : R (Icc 1 k) (a + ·) ∣ lcmInterval b k := by
  rw [R_dvd_iff]
  intro i hi j hj hn
  have hl := mem_Icc.mp hi
  have hr := mem_Icc.mp hj
  have h₁ := Nat.gcd_dvd_left (a+i) (a+j)
  have h₂ := Nat.gcd_dvd_right (a+i) (a+j)
  rcases lt_or_gt_of_ne hn with h|h
  · exact (Nat.dvd_sub h₂ h₁).trans
      ((Cross.upto (by omega) (by omega : a+j-(a+i) ≤ k)).trans (Signal.base_dvd _ _))
  · exact (Nat.dvd_sub h₁ h₂).trans
      ((Cross.upto (by omega) (by omega : a+i-(a+j) ≤ k)).trans (Signal.base_dvd _ _))

theorem directed (a b k : ℕ) :
    ∏ i ∈ Icc 1 k, debt (a + i) (lcmInterval b k) =
      debt (lcmInterval a k) (lcmInterval b k) := by
  have hp : ∀ i ∈ Icc 1 k, 0 < a + i := by intro i hi; have := mem_Icc.mp hi; omega
  have h := split_above (Icc 1 k) (a + ·) hp (lcmInterval_pos b k) (repeat_dvd a b k)
  rw [interval] at h
  exact (Nat.div_eq_of_eq_mul_right
    (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos a k)) h).symm

theorem reversal (f : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ Icc 1 k, f (k + 1 - i)) = ∏ i ∈ Icc 1 k, f i := by
  apply Finset.prod_bij (fun i _ => k + 1 - i)
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i hi j hj he
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    omega
  · intro j hj
    have := mem_Icc.mp hj
    exact ⟨k + 1 - j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · exact fun _ _ => rfl

theorem total (hm : n + k ≤ m) :
    ∏ i ∈ Icc 1 k, cost m n k i = distance (lcmInterval n k) (lcmInterval m k) := by
  calc
    _ = ∏ i ∈ Icc 1 k, debt (n + i) (lcmInterval m k) *
        debt (m + (k + 1 - i)) (lcmInterval n k) := by
      apply prod_congr rfl
      intro i hi
      exact MirrorCost.exact hm (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    _ = _ := by
      rw [prod_mul_distrib,directed,reversal (fun j => debt (m+j) (lcmInterval n k)),directed]
      rfl

theorem reduced {a b A B v : ℕ} (hv : 0 < v) (hc : A.Coprime B)
    (ha : a = v * A) (hb : b = v * B) : distance a b = A * B := by
  rw [distance,debt,debt,ha,hb,Nat.gcd_mul_left,Nat.gcd_mul_left,hc.gcd_eq_one,hc.symm.gcd_eq_one,
    mul_one,Nat.mul_div_cancel_left _ hv,Nat.mul_div_cancel_left _ hv]

end Erdos677.MirrorTotal
