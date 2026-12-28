module

public import LeanSmallProblems.Erdos677.PascalSum
public import LeanSmallProblems.Erdos677.ShiftGlue

/-!
# 给定最高层后，一个素数处的精确自由度

截到任意深度时，进位总数取遍中间整数，包括素数二。
-/

@[expose] public section
namespace Erdos677.PascalRoom
open Finset PascalPeak Period
open scoped Nat

variable {a b k p q N j r : ℕ}

def bit (a k q : ℕ) : ℕ := if q ≤ a % q + k % q then 1 else 0

def hits (a k p N : ℕ) := ∑ e ∈ Ioc 0 N, bit a k (p ^ e)

def room (k p N : ℕ) := ∑ e ∈ Ioc 0 N, if p ^ e ∣ k then 0 else 1

theorem keep (h : a ≡ b [MOD p ^ N]) (k : ℕ) : hits a k p N = hits b k p N := by
  apply sum_congr rfl
  intro e he
  have hh : a % p ^ e = b % p ^ e := h.of_dvd (pow_dvd_pow p (mem_Ioc.mp he).2)
  rw [bit,bit,hh]

theorem bound (hp : 0 < p) (a k N : ℕ) : hits a k p N ≤ room k p N := by
  apply sum_le_sum
  intro e _
  unfold bit
  have := Nat.mod_lt a (pow_pos hp e)
  simp only [Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> omega

theorem end_left (hp : 0 < p) (k N : ℕ) : hits 0 k p N = 0 := by
  apply sum_eq_zero
  intro e _
  simp [bit, (Nat.mod_lt k (pow_pos hp e)).not_ge]

theorem end_right (hp : 0 < p) (k N : ℕ) : hits (p ^ N - 1) k p N = room k p N := by
  apply sum_congr rfl
  intro e he
  have hq := pow_pos hp e
  have h : p ^ e ∣ p ^ N - 1 + 1 := by
    rw [Nat.sub_add_cancel (pow_pos hp N)]
    exact pow_dvd_pow p (mem_Ioc.mp he).2
  have hm : (p ^ N - 1) % p ^ e = p ^ e - 1 := by
    have ht : p ^ e ∣ (p ^ N - 1) % p ^ e + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp h
    have := Nat.le_of_dvd (Nat.succ_pos _) ht
    have := Nat.mod_lt (p ^ N - 1) hq
    omega
  rw [bit,hm]
  by_cases hz : p ^ e ∣ k
  · rw [ite_eq_left hz,Nat.dvd_iff_mod_eq_zero.mp hz]
    split <;> omega
  · have h₀ := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hz)
    rw [ite_eq_right hz,ite_eq_left (by omega)]

/-- 若新层的阈值靠右，所有原值可保留。靠左时所有原值可同时加一。
缺少的一端由两个极端剩余类给出。 -/
theorem fill (hp : 2 ≤ p) (hj : j ≤ room k p N) :
    ∃ a < p ^ N, hits a k p N = j := by
  have hp₀ : 0 < p := by omega
  induction N generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero (by simpa [room] using hj)
    exact ⟨0,by simp,by simp [hits,hj]⟩
  | succ N ih =>
    have hq := pow_pos hp₀ N
    have ht : p ^ N + p ^ N ≤ p ^ (N + 1) := by
      rw [pow_succ, ← mul_two]
      exact Nat.mul_le_mul_left _ hp
    have hle : room k p (N + 1) ≤ room k p N + 1 := by
      unfold room
      rw [sum_Ioc_succ_top (Nat.zero_le _)]
      split <;> omega
    by_cases hz : j = 0
    · exact ⟨0,by omega, (end_left hp₀ _ _).trans hz.symm⟩
    by_cases hm : j = room k p (N + 1)
    · exact ⟨p ^ (N + 1) - 1,by omega,(end_right hp₀ _ _).trans hm.symm⟩
    have step (x : ℕ) : hits x k p (N + 1) = hits x k p N + bit x k (p ^ (N + 1)) :=
      sum_Ioc_succ_top (Nat.zero_le _) _
    by_cases hl : p ^ N + k % p ^ (N + 1) ≤ p ^ (N + 1)
    · obtain ⟨x,hx,he⟩ := ih (show j ≤ room k p N by omega)
      refine ⟨x,by omega,?_⟩
      rw [step,he,bit,Nat.mod_eq_of_lt (by omega : x < p ^ (N + 1))]
      split <;> omega
    · obtain ⟨x,hx,he⟩ := ih (show j - 1 ≤ room k p N by omega)
      refine ⟨x + p ^ N,by omega,?_⟩
      have hmod : x + p ^ N ≡ x [MOD p ^ N] := by simp [Nat.ModEq]
      rw [step,keep hmod,he,bit,Nat.mod_eq_of_lt (by omega : x + p ^ N < p ^ (N + 1))]
      split <;> omega

theorem read (hp : p.Prime) (a k : ℕ) (hk : 0 < k) :
    (loss a k).factorization p =
      (loss 0 k).factorization p + hits a k p (Nat.log p k) := by
  have ht := Nat.log_mono_right (b := p) (Nat.sub_le k 1)
  rw [layers _ hp ht,layers _ hp ht,hits,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hq := pow_pos hp.pos e
  have hl := Nat.pow_le_of_le_log hk.ne' (mem_Ioc.mp he).2
  have := Nat.div_pos hl hq
  change ShiftPulse.cnt a k (p ^ e) - 1 = ShiftPulse.cnt 0 k (p ^ e) - 1 + _
  rw [ShiftPulse.read _ _ hq, ShiftPulse.read _ _ hq, bit, Nat.zero_mod, zero_add,
    ite_eq_right (Nat.mod_lt k hq).not_ge]
  split <;> omega

theorem top_balance (hp : p.Prime) (a r : ℕ) :
    (top a r).factorization p + hits a (r + 1) p (Nat.log p (r + 1)) =
      (PascalPeak.budget r).factorization p := by
  have h (x : ℕ) : (loss x (r + 1)).factorization p + (top x r).factorization p =
      (r !).factorization p := by
    have h₁ : loss x (r + 1) * top x r = r ! :=
      Nat.mul_div_cancel' (Erdos677.Alignment.loss_dvd (Nat.succ_pos r) x)
    rw [← Finsupp.add_apply, ← Nat.factorization_mul (loss_pos _ _).ne' (top_pos _ _).ne', h₁]
  have h₀ := h 0
  have ha := h a
  rw [read hp a (r + 1) (by omega)] at ha
  rw [base] at h₀
  omega

end Erdos677.PascalRoom
