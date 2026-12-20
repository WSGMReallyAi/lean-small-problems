module

public import LeanSmallProblems.Erdos677.Crossing

/-!
# Erdős 677 在任意半宽的带内删去多条直线

只用一个依赖 k 的高度阈值。可同时选择正带或反带、带宽和要删去的格集。
-/

@[expose] public section
namespace Erdos677.Radius
open Finset Packets Recurrence Overlap
open scoped Nat

def budget (k : ℕ) := 2^(2*k+1) * (2*k)! * Nat.lcmUpto k * (2*Nat.lcmUpto k) * k^(2*k+1)

def limit (k : ℕ) := max ((k-1)! * 4^(6*k))
  (budget k ^ 2 * Nat.lcmUpto k ^ 3 * (2*k)^(2*k))

private lemma coeff_bound (k j : ℕ) : coeffs k j ≤ k^(2*j+1) := by
  induction j with
  | zero => simp [coeffs]
  | succ j ih =>
    rw [coeffs,show 2*(j+1)+1=2+(2*j+1) by omega,pow_add]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem budget_bound {k j : ℕ} (hk : 0 < k) (hj : j < k) : bound k j ≤ budget k := by
  have hf := Nat.factorial_le (show 2*j ≤ 2*k by omega)
  unfold bound budget cost
  apply max_le
  · have h : coeffs k j ≤ k^(2*k+1) :=
      (coeff_bound k j).trans (Nat.pow_le_pow_right hk (by omega))
    calc
      _ = 1 * (2*j)! * Nat.lcmUpto k * (2*Nat.lcmUpto k) * coeffs k j := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ (by decide)
  · gcongr; omega

private lemma slope {k m : ℕ} (hk : 2 ≤ k) (hu : limit k ≤ m) :
    (k-1)! * 4^(2*k*k) < (m+1)^(k/2) := by
  have h : (k-1)! * 4^(6*k) ≤ m := (le_max_left _ _).trans hu
  have hp : k/2 ≠ 0 := by omega
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h) hp)
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul (Nat.le_self_pow hp _) (Nat.pow_le_pow_right (by decide)
    (by rw [mul_comm (6*k),show k/2*(6*k) = (k/2*6)*k by ring]
        exact Nat.mul_le_mul_right _ (by omega)))

private lemma cell_loc {m n k : ℕ} {z : ℕ × ℕ} (hz : z ∈ grid k) :
    m+z.1 ∈ Ioc m (m+k) ∧ n+z.2 ∈ Ioc n (n+k) := by
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  simp only [mem_Ioc] at *
  omega

/-- 对一组任意选取的格子，只支付一次公因数平方界中的 L³。 -/
theorem occupancy {m n k X : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) {s : Finset (ℕ × ℕ)} (hs : s ⊆ grid k) :
    mass m n k s ^ 2 ≤ Nat.lcmUpto k ^ 3 * (2*k*X)^#(occupied m n k s) := by
  rw [Overlap.mass,← prod_filter_ne_one (f := packet m n k)]
  apply Cuts.single_loss _ _ (pow_pos (Nat.lcmUpto_pos k) _)
  · intro z hz
    obtain ⟨hi,hj⟩ := cell_loc (m := m) (n := n) (hs (mem_filter.mp hz).1)
    apply (Cross.cross_square hk hm he hi hj
      ((packet_dvd _ _ _ _).trans (Nat.gcd_dvd_left _ _))
      ((packet_dvd _ _ _ _).trans (Nat.gcd_dvd_right _ _))).trans
    apply Nat.mul_le_mul_left
    obtain ⟨_,h₁⟩ := mem_Ioc.mp hi
    obtain ⟨_,h₂⟩ := mem_Ioc.mp hj
    exact (show m+z.1+(n+z.2) ≤ 2*X by omega).trans (Nat.mul_le_mul_right _ (by omega))
  · intro z hz w hw hn
    obtain ⟨hi,hj⟩ := cell_loc (m := m) (n := n) (hs (mem_filter.mp hz).1)
    obtain ⟨hi',hj'⟩ := cell_loc (m := m) (n := n) (hs (mem_filter.mp hw).1)
    have hh := Cuts.pair_bound hk hm he.dvd (slope hk hu) hi hj hi' hj'
      (fun h ↦ hn (Prod.ext (by omega) (by omega)))
    have hp (v : ℕ × ℕ) (hv : v ∈ grid k) : packet m n k v ≤ cell m n v :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.zero_lt_of_lt (mem_Ioc.mp (cell_loc
        (m := m) (n := n) hv).1).1)) (packet_dvd _ _ _ _)
    apply (Nat.mul_le_mul (hp _ (hs (mem_filter.mp hw).1))
      (hp _ (hs (mem_filter.mp hz).1))).trans
    apply hh.trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left _ (by omega)

/-- 删去的格子只要总乘积不超过 (2X)^t，剩余占用格数至少为 2(j+1-t)。 -/
theorem survive {m n k X j t : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) {s : Finset (ℕ × ℕ)} (hs : isBand k j s)
    (R : Finset (ℕ × ℕ)) (hR : mass m n k (s ∩ R) ≤ (2 * X) ^ t) :
    2*(j+1-t) ≤ #(occupied m n k (s \ R)) := by
  have hm' : n+k < m := hm.lt_of_ne (by
    intro h
    rw [← h] at he
    exact erdos_677_boundary k (by omega) n he)
  let q := #(occupied m n k (s \ R))
  let W := mass m n k (s \ R)
  let L := Nat.lcmUpto k
  have hW : W^2 ≤ L^3*(2*k*X)^q :=
    occupancy hk hm hx he hu (sdiff_subset.trans (subset hs))
  have ha := (lower hm' hx le_rfl he.dvd hj hs).trans
    (Nat.mul_le_mul_right _ (budget_bound (by omega) hj))
  rw [← apart (t := R)] at ha
  have hb := ha.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR))
  by_contra! h
  change q < 2*(j+1-t) at h
  have hp : 0 < X := by omega
  have h₀ : budget k ^ 2 * L^3 * ((2*k)^q*2^(2*t)) < X := by
    apply lt_of_le_of_lt _ (show limit k < X by omega)
    apply le_trans _ (le_max_right _ _)
    apply Nat.mul_le_mul_left
    calc
      _ ≤ (2*k)^q*(2*k)^(2*t) := by gcongr; omega
      _ = _ := (pow_add _ _ _).symm
      _ ≤ (2*k)^(2*k) := Nat.pow_le_pow_right (by omega) (by omega)
  have bad : X^((j+1)*2) < X^((j+1)*2) := by
    calc
      _ ≤ (budget k * (W * (2*X)^t))^2 := by rw [pow_mul]; exact Nat.pow_le_pow_left hb _
      _ = budget k^2 * (W^2 * ((2*X)^t)^2) := by rw [mul_pow,mul_pow]
      _ ≤ budget k^2 * (L^3*(2*k*X)^q * ((2*X)^t)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hW)
      _ = budget k^2*L^3*((2*k)^q*2^(2*t)) * X^(q+2*t) := by
        rw [← pow_mul,mul_comm t 2,mul_pow (2*k),mul_pow 2 X,pow_add]
        ring
      _ < X*X^(q+2*t) := Nat.mul_lt_mul_of_pos_right h₀ (pow_pos hp _)
      _ ≤ X^((j+1)*2) := by rw [← pow_succ']; exact Nat.pow_le_pow_right hp (by omega)
  exact bad.false

/-- 删去一切互素因子整除 T 的格。T 可以是被删直线对应整数的乘积。 -/
theorem avoid {m n k X j t T : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) {s : Finset (ℕ × ℕ)} (hs : isBand k j s)
    (hp : 0 < T) (ht : T ≤ (2 * X) ^ t) :
    2*(j+1-t) ≤ #(s.filter fun z ↦ ¬ packet m n k z ∣ T) := by
  let R := s.filter fun z ↦ packet m n k z ∣ T
  have hr : mass m n k (s ∩ R) ∣ T :=
    product_dvd le_rfl (inter_subset_left.trans (subset hs))
      (fun _ hz ↦ (mem_filter.mp (mem_inter.mp hz).2).2)
  apply (survive hk hm hx he hu hj hs R ((Nat.le_of_dvd hp hr).trans ht)).trans
  apply card_le_card
  intro z hz
  obtain ⟨hz',hn⟩ := mem_sdiff.mp (mem_filter.mp hz).1
  exact mem_filter.mpr ⟨hz',fun h ↦ hn (mem_filter.mpr ⟨hz',h⟩)⟩

end Erdos677.Radius
