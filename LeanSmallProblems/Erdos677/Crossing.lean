module

public import LeanSmallProblems.Erdos677.Radius
public import LeanSmallProblems.Erdos677.Interpolate

/-!
# Erdős 677 两个任意半宽的联合约束

交集乘积既可用两个窗口的最大公因数控制，也可用任意阶整除证书控制。
-/

@[expose] public section
namespace Erdos677.Radius
open Finset Packets Recurrence Overlap
open scoped Nat

def isBand (k j : ℕ) (s : Finset (ℕ × ℕ)) := s = strip k j ∨ s = anti k j

def bound (k j : ℕ) :=
  max (2 * Nat.lcmUpto k * coeffs k j * (2*j)! * Nat.lcmUpto k) (cost k j)

theorem subset {k j : ℕ} {s : Finset (ℕ × ℕ)} (hs : isBand k j s) : s ⊆ grid k := by
  rcases hs with rfl | rfl <;> exact filter_subset _ _

theorem lower {m n k r X j : ℕ} (hm : n + k < m) (hx : X = m + n + k + 1)
    (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) (hj : j < k)
    {s : Finset (ℕ × ℕ)} (hs : isBand k j s) :
    X^(j+1) ≤ bound k j * mass m n k s := by
  rcases hs with rfl | rfl
  · have ho (i : ℕ) : 0 < odds i := by
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => rw [odds]; positivity
    rw [hx]
    exact ((Nat.le_mul_of_pos_left _ (ho j)).trans (strip_uniform hm.le hr he hj)).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (anti_uniform hm hx hr he hj).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem normal_dvd {m n k d j : ℕ} (hm : m = n + d) (hd : j < d) :
    mass m n k (strip k j) ∣ window d j := by
  apply product_dvd le_rfl (filter_subset _ _)
  rintro ⟨i,l⟩ hz
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
  dsimp only at h₁ h₂
  have h : m+i-(n+l) ∈ Ioc (d-j-1) (d+j) := mem_Ioc.mpr (by omega)
  have hw : packet m n k (i,l) ∣ m+i-(n+l) := (packet_dvd _ _ _ _).trans
    (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  exact hw.trans (dvd_prod_of_mem (fun i ↦ i) h)

theorem anti_dvd {m n k X j : ℕ} (hx : X = m + n + k + 1) (hj : j < X) :
    mass m n k (anti k j) ∣ window X j := by
  apply product_dvd le_rfl (filter_subset _ _)
  rintro ⟨i,l⟩ hz
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
  dsimp only at h₁ h₂
  have h : m+i+(n+l) ∈ Ioc (X-j-1) (X+j) := mem_Ioc.mpr (by omega)
  have hw : packet m n k (i,l) ∣ m+i+(n+l) := (packet_dvd _ _ _ _).trans
    (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  exact hw.trans (dvd_prod_of_mem (fun i ↦ i) h)

theorem intersection_dvd {m n k X d a b : ℕ} (hm : m = n + d)
    (hx : X = m + n + k + 1) (ha : a < d) (hb : b < X) :
    mass m n k (strip k a ∩ anti k b) ∣ (window d a).gcd (window X b) := by
  exact Nat.dvd_gcd
    ((prod_dvd_prod_of_subset _ _ _ inter_subset_left).trans (normal_dvd hm ha))
    ((prod_dvd_prod_of_subset _ _ _ inter_subset_right).trans (anti_dvd hx hb))

private lemma combine {X a D U I e J : ℕ} (h : X ^ a ≤ D * U)
    (hi : I ^ e ≤ J) {V : ℕ} (hv : V * I = U) :
    X^(a*e) ≤ (D*V)^e*J := by
  rw [pow_mul]
  apply (Nat.pow_le_pow_left h e).trans
  rw [← hv,← mul_assoc,mul_pow]
  exact Nat.mul_le_mul_left _ hi

/-- 任意两带可独立选宽。交集的 e 次幂上界同时传给两侧差集和并集。 -/
theorem joint {m n k r X a b e J : ℕ} (hm : n + k < m) (hx : X = m + n + k + 1)
    (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) (ha : a < k) (hb : b < k)
    {s t : Finset (ℕ × ℕ)} (hs : isBand k a s) (ht : isBand k b t)
    (hi : mass m n k (s ∩ t) ^ e ≤ J) :
    X^((a+1)*e) ≤ (bound k a * mass m n k (s \ t))^e * J ∧
    X^((b+1)*e) ≤ (bound k b * mass m n k (t \ s))^e * J ∧
    X^((a+b+2)*e) ≤ (bound k a * bound k b * mass m n k (s ∪ t))^e * J := by
  have h₁ := lower hm hx hr he ha hs
  have h₂ := lower hm hx hr he hb ht
  have h₃ := Nat.mul_le_mul h₁ h₂
  rw [← pow_add,show a+1+(b+1)=a+b+2 by omega,mul_mul_mul_comm (bound k a)] at h₃
  exact ⟨combine h₁ hi apart,combine h₂ hi (by rw [inter_comm]; exact apart),
    combine h₃ hi (account _ _ _ _ _)⟩

/-- 给定一个非零整数，只要它在每个交叠格都可被指定次幂整除即可使用。 -/
theorem certificate {m n k r X a b e : ℕ} (hm : n + k < m) (hx : X = m + n + k + 1)
    (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) (ha : a < k) (hb : b < k)
    {s t : Finset (ℕ × ℕ)} (hs : isBand k a s) (ht : isBand k b t)
    {z : ℤ} (hz : z ≠ 0) (hd : ∀ w ∈ s ∩ t, (cell m n w : ℤ) ^ e ∣ z) :
    X^((a+1)*e) ≤ (bound k a * mass m n k (s \ t))^e * z.natAbs ∧
    X^((b+1)*e) ≤ (bound k b * mass m n k (t \ s))^e * z.natAbs ∧
    X^((a+b+2)*e) ≤ (bound k a * bound k b * mass m n k (s ∪ t))^e * z.natAbs := by
  apply joint hm hx hr he ha hb hs ht
  rw [Overlap.mass,← prod_pow]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
    (orders_dvd le_rfl (inter_subset_left.trans (subset hs)) (fun _ ↦ e) hd)

end Erdos677.Radius
