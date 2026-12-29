module

public import LeanSmallProblems.Erdos677.ShiftPeak

/-!
# 固定长度时损耗的可取指数没有缺口
-/

@[expose] public section
namespace Erdos677.BandDigit
open Finset

variable {p k t n z w : ℕ}

def pulse (n k q : ℕ) : ℕ := if q ≤ n % q + k % q then 1 else 0

def total (k p t n : ℕ) := ∑ e ∈ Ioc 0 t, pulse n k (p ^ e)

def room (k p t : ℕ) := ∑ e ∈ Ioc 0 t, if p ^ e ∣ k then 0 else 1

lemma step (k p t n : ℕ) :
    total k p (t+1) n = total k p t n + pulse n k (p ^ (t+1)) := by
  have hi : Ioc 0 (t+1) = insert (t+1) (Ioc 0 t) := by
    ext i; simp only [mem_insert,mem_Ioc]; omega
  rw [total,hi,sum_insert (by simp),add_comm,total]

lemma capacity (k p t : ℕ) :
    room k p (t+1) = room k p t + if p ^ (t+1) ∣ k then 0 else 1 := by
  have hi : Ioc 0 (t+1) = insert (t+1) (Ioc 0 t) := by
    ext i; simp only [mem_insert,mem_Ioc]; omega
  rw [room,hi,sum_insert (by simp),add_comm,room]

lemma congr (h : n ≡ z [MOD p ^ t]) (k : ℕ) : total k p t n = total k p t z := by
  refine sum_congr rfl fun e he => ?_
  have hc : n % p ^ e = z % p ^ e := h.of_dvd (pow_dvd_pow p (mem_Ioc.mp he).2)
  rw [pulse,pulse,hc]

lemma upper (hp : 0 < p) (k t n : ℕ) : total k p t n ≤ room k p t := by
  refine sum_le_sum fun e _ => ?_
  have ht := Nat.mod_lt n (pow_pos hp e)
  simp only [pulse,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> omega

lemma bot (hp : 0 < p) (k t : ℕ) : total k p t 0 = 0 := by
  refine sum_eq_zero fun e _ => ?_
  simp [pulse,(Nat.mod_lt k (pow_pos hp e)).not_ge]

lemma top (hp : 0 < p) (k t : ℕ) : total k p t (p ^ t - 1) = room k p t := by
  refine sum_congr rfl fun e he => ?_
  have h : p ^ t - 1 ≡ p ^ e - 1 [MOD p ^ e] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (pow_pos hp t), Nat.sub_add_cancel (pow_pos hp e)]
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p (mem_Ioc.mp he).2)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  have hb := pow_pos hp e
  have ht : (p ^ t - 1) % p ^ e = p ^ e - 1 :=
    by unfold Nat.ModEq at h; rw [h,Nat.mod_eq_of_lt (by omega : p ^ e - 1 < p ^ e)]
  simp only [pulse,ht,Nat.dvd_iff_mod_eq_zero]
  have := Nat.zero_le (k % p ^ e)
  have := Nat.sub_add_cancel hb
  split_ifs <;> omega

theorem fill (hp : 1 < p) (hw : w ≤ room k p t) :
    ∃ n < p ^ t, total k p t n = w := by
  have hp' : 0 < p := by omega
  induction t generalizing w with
  | zero =>
    have hz : w = 0 := Nat.eq_zero_of_le_zero (hw.trans (by simp [room]))
    exact ⟨0,by simp,by simp [total,hz]⟩
  | succ t ih =>
    have ht := pow_pos hp' t
    have hu : p ^ t < p ^ (t+1) := pow_lt_pow_right₀ hp (Nat.lt_succ_self _)
    have hk := Nat.mod_lt k (pow_pos hp' (t+1))
    by_cases hz : p ^ t + k % p ^ (t+1) ≤ p ^ (t+1)
    · by_cases hc : w ≤ room k p t
      · obtain ⟨n,hn,he⟩ := ih hc
        refine ⟨n,hn.trans hu,?_⟩
        rw [step,he,pulse,Nat.mod_eq_of_lt (hn.trans hu),ite_eq_right (by omega),add_zero]
      have he : w = room k p (t+1) := by rw [capacity] at hw ⊢; split_ifs at * <;> omega
      exact ⟨_,by exact Nat.sub_lt (pow_pos hp' (t+1)) one_pos,(top hp' k (t+1)).trans he.symm⟩
    by_cases hw' : w = 0
    · exact ⟨0,pow_pos hp' _,(bot hp' _ _).trans hw'.symm⟩
    obtain ⟨n,hn,he⟩ := ih (show w - 1 ≤ room k p t by
      rw [capacity] at hw; split at hw <;> omega)
    let z := p ^ (t+1) - p ^ t + n
    have hlt : z < p ^ (t+1) := by unfold z; omega
    have hm : z ≡ n [MOD p ^ t] := by
      have hd := Nat.dvd_sub (pow_dvd_pow p (Nat.le_succ t)) (dvd_refl _)
      simpa [z] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right n
    refine ⟨z,hlt,?_⟩
    rw [step,congr hm,he,pulse,Nat.mod_eq_of_lt hlt,ite_eq_left (by
      have ht' := Nat.sub_add_cancel hu.le
      have h₂ : p ^ t + p ^ t ≤ p ^ (t+1) := by
        rw [pow_succ,← mul_two]
        exact Nat.mul_le_mul_left _ hp
      unfold z; linarith only [ht',lt_of_not_ge hz,h₂,Nat.zero_le n])]
    omega

end Erdos677.BandDigit
