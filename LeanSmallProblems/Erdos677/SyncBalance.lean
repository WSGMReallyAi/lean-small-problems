module

public import LeanSmallProblems.Erdos677.SyncClear
public import LeanSmallProblems.Erdos677.SlotBalance

/-!
# 同位置删除同时保留两个最小公倍数的比

不要求连续、排序或已知两端平衡。
-/

@[expose] public section
namespace Erdos677.SyncBalance
open Finset MirrorCost SyncClear

def value (S : Finset ℕ) (Z t : ℕ → ℕ) := S.lcm (fun i => Z i / t i)

def shared (S : Finset ℕ) (Z t : ℕ → ℕ) (d : ℕ) :=
  S.lcm (fun i => (Z i).gcd d / t i)

variable {S : Finset ℕ} {Z t : ℕ → ℕ} {d i j : ℕ}

lemma lift (hl : legal S Z t d) (hi : i ∈ S) :
    t i * shared S Z t d ∣ d := by
  have ht := (hl.1 i hi).trans (Nat.gcd_dvd_right _ _)
  rw [← Nat.dvd_div_iff_mul_dvd ht]
  apply Finset.lcm_dvd
  intro j hj
  by_cases h : i = j
  · subst j
    rw [Nat.dvd_div_iff_mul_dvd ht,Nat.mul_div_cancel' (hl.1 i hi)]
    exact Nat.gcd_dvd_right _ _
  · rw [Nat.dvd_div_iff_mul_dvd ht]
    exact (Nat.mul_dvd_mul dvd_rfl (Nat.div_dvd_of_dvd (hl.1 j hj))).trans (hl.2 i hi j hj h)

lemma pos (hd : 0 < d) (hl : legal S Z t d) : 0 < shared S Z t d := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  have hg := Nat.gcd_pos_of_pos_right (Z i) hd
  exact (Nat.div_pos (Nat.le_of_dvd hg (hl.1 i hi))
    (Nat.pos_of_dvd_of_pos (hl.1 i hi) hg)).ne'

lemma read (hl : legal S Z t d) (hi : i ∈ S) :
    (Z i / t i).gcd (shared S Z t d) = (Z i).gcd d / t i := by
  have ht := hl.1 i hi
  have hz := ht.trans (Nat.gcd_dvd_left _ _)
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_div_iff_mul_dvd ht,← Nat.gcd_mul_left,Nat.mul_div_cancel' hz]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (lift hl hi))
  · refine Nat.dvd_gcd ?_ (dvd_lcm (f := fun j => (Z j).gcd d / t j) hi)
    rw [Nat.dvd_div_iff_mul_dvd hz,Nat.mul_div_cancel' ht]
    exact Nat.gcd_dvd_left _ _

theorem remainder (hd : 0 < d) (hl : legal S Z t d) :
    debt (value S Z t) (shared S Z t d) = debt (S.lcm Z) d := by
  rw [value,← SlotError.collect (pos hd hl),← SlotError.collect hd]
  refine Finset.lcm_congr rfl fun i hi => ?_
  rw [debt,read hl hi,Nat.div_div_eq_div_mul,Nat.mul_div_cancel' (hl.1 i hi)]
  rfl

theorem formula (hd : 0 < d) (hl : legal S Z t d) :
    value S Z t = debt (S.lcm Z) d * shared S Z t d := by
  have he : shared S Z t d ∣ value S Z t := by
    apply Finset.lcm_dvd
    intro i hi
    rw [← read hl hi]
    exact (Nat.gcd_dvd_left _ _).trans (dvd_lcm (f := fun j => Z j / t j) hi)
  rw [← remainder hd hl,debt,Nat.gcd_eq_right he,Nat.div_mul_cancel he]

lemma move (hl : legal S Z t d) : legal S (fun i => Z i + d) t d := by
  have he (i : ℕ) : (Z i + d).gcd d = (Z i).gcd d := by simp [Nat.gcd_comm]
  exact ⟨fun i hi => (he i).symm ▸ hl.1 i hi,fun i hi j hj hn => by
    rw [he j]
    exact hl.2 i hi j hj hn⟩

lemma common (S : Finset ℕ) (Z t : ℕ → ℕ) (d : ℕ) :
    shared S (fun i => Z i + d) t d = shared S Z t d := by
  apply Finset.lcm_congr rfl
  intro i _
  simp [Nat.gcd_comm]

theorem balance (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hl : legal S Z t d) :
    value S Z t = value S (fun i => Z i + d) t ↔
      S.lcm Z = S.lcm (fun i => Z i + d) := by
  rw [formula hd hl,formula hd (move hl),common,Nat.mul_right_cancel_iff (pos hd hl),
    SlotBalance.cancel hz hd (fun i _ => rfl),SlotError.collect hd,SlotError.collect hd]

end Erdos677.SyncBalance
