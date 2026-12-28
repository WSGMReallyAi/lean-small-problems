module

public import LeanSmallProblems.Erdos677.QuotientJet
public import LeanSmallProblems.Erdos677.Alignment

/-!
# 把任意节点的插值检验接到真实的周期系数

读数只用各插值节点处的连续积及它的截断。检验是否通过可由两段最小公倍数
的差反读，用于比较多个检验的联合信息量。
-/

@[expose] public section
namespace Erdos677.QuotientRead
open Finset QuotientBudget QuotientJet Period
open scoped Nat

def read (m n k : ℕ) (xs : List ℤ) : ℤ :=
  coef n m k * sample m k xs - coef m n k * sample n k xs

def passes (m n k : ℕ) (xs : List ℤ) :=
  (k ! : ℤ) * xs.prod ∣ scale k xs.length * read m n k xs

def row (m n k r x : ℕ) := passes m n k (List.replicate r (x : ℤ))

def mass (m n k : ℕ) := coef n m k * loss m k

def delta (m n k : ℕ) : ℤ := (lcmInterval m k : ℕ) - (lcmInterval n k : ℕ)

variable {m n k x r : ℕ}

theorem mass_eq (m n k : ℕ) : mass m n k = (loss n k).lcm (loss m k) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (loss m k) (loss_pos n k))
  rw [Nat.gcd_mul_lcm,mass,← mul_assoc,coef,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem evaluate (m n k : ℕ) :
    (coef n m k : ℤ) * block m k - (coef m n k : ℤ) * block n k =
      (mass m n k : ℤ) * delta m n k := by
  have hs : mass n m k = mass m n k := by rw [mass_eq,mass_eq,Nat.lcm_comm]
  rw [at_nat,at_nat,← recover,← recover,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← mul_assoc,
    ← Nat.cast_mul,← Nat.cast_mul]
  change (mass m n k : ℤ) * lcmInterval m k - (mass n m k : ℤ) * lcmInterval n k = _
  rw [hs,← mul_sub]; rfl

theorem criterion (m n k : ℕ) (xs : List ℤ) :
    passes m n k xs ↔ (k ! : ℤ) * xs.prod ∣
      scale k xs.length * (mass m n k : ℤ) * delta m n k := by
  have ht := dvd_sub (dvd_mul_of_dvd_left (test m k xs) (coef n m k : ℤ))
    (dvd_mul_of_dvd_left (test n k xs) (coef m n k : ℤ))
  have hv : (k ! : ℤ) * xs.prod ∣ scale k xs.length * (mass m n k : ℤ) * delta m n k -
      scale k xs.length * read m n k xs := by
    rw [mul_assoc,← evaluate]
    unfold read
    convert ht using 1
    ring
  exact ⟨fun h => (dvd_add hv h).trans (by rw [sub_add_cancel]),fun h => by
    unfold passes
    simpa only [sub_sub_cancel] using dvd_sub h hv⟩

theorem at_row (m n k r x : ℕ) :
    row m n k r x ↔ ((k ! * x ^ r : ℕ) : ℤ) ∣
      scale k r * (mass m n k : ℤ) * delta m n k := by
  simp [row,criterion,List.prod_replicate]

theorem necessary (hc : lcmInterval m k = lcmInterval n k) (xs : List ℤ) :
    passes m n k xs := by
  rw [criterion,delta,hc,sub_self,mul_zero]
  exact dvd_zero _

theorem reduce (hk : 0 < k) (ht : row m n k r x) :
    k * x ^ r ∣ scale k r * (delta m n k).natAbs := by
  have hh := Int.natCast_dvd.mp ((at_row _ _ _ _ _).mp ht)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hh
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos (k-1))
  rw [← mul_assoc,show (k-1)! * k = (k !) by
    simpa [Nat.sub_add_cancel hk,mul_comm] using (Nat.factorial_succ (k-1)).symm]
  apply hh.trans
  rw [mul_comm (scale k r),mul_assoc]
  exact Nat.mul_dvd_mul_right (Alignment.scaled_loss hk m n) _

theorem all_powers {z : ℕ} (h : ∀ x ∈ Ioc m (m + k), x ^ r ∣ z) :
    lcmInterval m k ^ r ∣ z := by
  by_cases hz : z = 0
  · rw [hz]; exact dvd_zero _
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ (lcmInterval_pos _ _).ne') hz]
  intro p hp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases he : (lcmInterval m k).factorization p = 0
  · simp [he]
  obtain ⟨x,hx,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he)
    (Nat.ordProj_dvd _ _)
  rw [← hp.pow_dvd_iff_le_factorization hz,mul_comm,pow_mul]
  exact (pow_dvd_pow_of_dvd hd r).trans (h x hx)

theorem aggregate (hk : 0 < k) (h : ∀ x ∈ Ioc m (m + k), row m n k r x) :
    k * lcmInterval m k ^ r ∣ scale k r * (delta m n k).natAbs := by
  have hd : k ∣ scale k r * (delta m n k).natAbs :=
    (dvd_mul_right k _).trans (reduce hk (h (m+k) (mem_Ioc.mpr (by omega))))
  rw [← Nat.dvd_div_iff_mul_dvd hd]
  exact all_powers fun x hx => (Nat.dvd_div_iff_mul_dvd hd).mpr (reduce hk (h x hx))

end Erdos677.QuotientRead
