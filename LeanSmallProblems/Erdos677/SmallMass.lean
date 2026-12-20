module

public import LeanSmallProblems.Erdos677.Select

/-!
# 由两端的二项式界排除小总量
-/

@[expose] public section
namespace Erdos677.Height
open Finset Signal Period Packets
open scoped Nat

variable {k m n : ℕ}

theorem choose_floor (hk : 0 < k) (m : ℕ) :
    k * (m+k).choose k ≤ lcmInterval m k := by
  have h := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _))
    (prod_dvd_factorial_mul_lcmInterval' hk m)
  have hf := Nat.factorial_succ (k-1)
  rw [Nat.sub_add_cancel hk] at hf
  rw [prod_Ioc_eq_prodI,prodI_eq_factorial_mul_choose,hf,mul_comm k,mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)

theorem central_step (k : ℕ) :
    (2*(k+1)).choose (k+1) ≤ 4 * (2*k).choose k := by
  have h := Nat.add_one_mul_choose_eq (2*k+1) k
  rw [show 2*k+1+1 = 2*(k+1) by omega] at h
  have h' := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k = k+1 by omega] at h'
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [← h,mul_assoc]
  nlinarith [Nat.zero_le ((2*k).choose k)]

theorem central_shift (k s a b : ℕ) (h : a * (k + s + 1) ≤ b * (2 * k + s + 1)) :
    a * (2*k+s).choose k ≤ b * (2*k+s+1).choose k := by
  have hs := Nat.choose_mul_succ_eq (2*k+s) k
  rw [show 2*k+s+1-k = k+s+1 by omega] at hs
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (k+s))
  rw [mul_assoc,mul_assoc,← hs,mul_left_comm a,mul_left_comm b]
  exact Nat.mul_le_mul_left _ h

/-- 同时保留两个起点。右段的下界与左段的上界交叉比较。 -/
theorem two_ends (hk : 2 ≤ k) (he : lcmInterval m k = lcmInterval n k)
    {u v : ℕ} (hu : u ≤ m + k) (hv : n ≤ v) :
    3 * (k * u.choose k) ≤ (2*(k+v)).choose (k+v) := by
  have h : lcmInterval n k ∣ Nat.lcmUpto (k+v) := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    change x ∣ lcmInterval 0 (k+v)
    exact dvd_lcmInterval (by omega) (by omega)
  apply le_trans _ (scaled_lcm (k := k+v) (c := 3) (by omega) (by decide) (by omega))
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.mul_le_mul_left k (Nat.choose_le_choose k hu))
  apply le_trans (choose_floor (by omega) m)
  rw [he]
  exact Nat.le_of_dvd (Nat.lcmUpto_pos _) h

theorem left_start (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) :
    3 ≤ k ∧ 3 ≤ n ∧ n+k < m := by
  have h₃ : 3 ≤ k := by
    by_contra! hh
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact erdos_677_k_one m n hm he
    · exact erdos_677_k_two m n hm he
  have hs : n+k < m := hm.lt_of_ne (fun heq ↦ erdos_677_boundary k hk n (heq ▸ he))
  refine ⟨h₃,?_,hs⟩
  by_contra! hn
  have hp := Nat.choose_pos (show k ≤ 2*k by omega)
  have ha := central_step k
  by_cases h : n ≤ 1
  · have ht := two_ends (by omega) he (u := 2*k) (by omega) h
    have hl := Nat.mul_le_mul_right ((2*k).choose k) h₃
    omega
  have ht := two_ends (by omega) he (u := 2*k+2) (v := 2) (by omega) (by omega)
  have hl := Nat.mul_le_mul_right ((2*k+2).choose k) h₃
  have hb := central_step (k+1)
  have h₁ := central_shift k 0 7 4 (by omega)
  have h₂ := central_shift k 1 8 5 (by omega)
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ hb
  omega

theorem mass_floor (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) :
    18 * k ≤ total m n k := by
  obtain ⟨h₃,hn,hs⟩ := left_start hk hm he
  have hl : 18 * Nat.lcmUpto k ≤ (2*k+4).choose k := by
    have hc := scaled_lcm hk (c := 3) (by decide) (by omega)
    have h₁ := central_shift k 0 7 4 (by omega)
    have h₂ := central_shift k 1 8 5 (by omega)
    have h₄ := central_shift k 2 3 2 (by omega)
    have h₅ := central_shift k 3 10 7 (by omega)
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₄ h₅
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.lcmUpto_pos k)
  rw [Signal.total,full_mass,← he,Nat.gcd_self,mul_left_comm,mul_comm (Nat.lcmUpto k)]
  apply le_trans _ (choose_floor hk m)
  convert Nat.mul_le_mul_left k (hl.trans (Nat.choose_le_choose k
    (show 2*k+4 ≤ m+k by omega))) using 1
  ring

end Erdos677.Height
