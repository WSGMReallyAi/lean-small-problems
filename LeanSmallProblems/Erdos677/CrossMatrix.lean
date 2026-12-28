module

public import LeanSmallProblems.Erdos677.CrossCenter

/-!
# 同一张整数矩阵的全部十字等式

左端只含周期系数和带符号的下标差，右端只读行列分解及交点模四。
-/

@[expose] public section
namespace Erdos677.CrossMatrix
open Finset Packets Period RoughGrid CrossSymbol CrossCenter
open scoped NumberTheorySymbols
variable {m n k i j h : ℕ}

def leg (f : ℕ → ℕ) (i h : ℕ) :=
  J((i : ℤ) - h | f h) * J((h : ℤ) - i | f i)

def axis (k i : ℕ) (f : ℕ → ℕ) := ∏ h ∈ rest k i, leg f i h

def lhs (k D : ℕ) (W : ℕ → ℕ → ℕ) (i j : ℕ) :=
  J((D : ℤ) | W i j) * axis k i (fun h => W h j) * axis k j (W i)

noncomputable def rhs (m n k i j z : ℕ) :=
  qrSign (rough k (m+i)) (rough k (n+j)) * qrSign z z *
    J((↑(low k (m+i)) : ℤ) | rough k (n+j)) * J((↑(low k (n+j)) : ℤ) | rough k (m+i))

lemma axis_eq (f : ℕ → ℕ) (ho : ∀ h ∈ rest k i, Odd (f h))
    (hd : ∀ h ∈ rest k i, f h ∣ m + h) :
    axis k i f = J((↑(m+i) : ℤ) | ∏ h ∈ rest k i, f h) * delta k i (f i) := by
  rw [arm f ho hd, delta, ← prod_mul_distrib]
  rfl

lemma left_dvd (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    Z m n k i j ∣ m + i :=
  (divide _ (packetPlus m n hi hj)).trans ((packet_dvd _ _ _ _).trans (Nat.gcd_dvd_left _ _))

lemma right_dvd (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    Z m n k i j ∣ n + j :=
  (divide _ (packetPlus m n hi hj)).trans ((packet_dvd _ _ _ _).trans (Nat.gcd_dvd_right _ _))

lemma odd_of_unit {z : ℕ} (hk : 2 ≤ k) (hu : z.Coprime (Nat.lcmUpto k)) : Odd z :=
  (hu.of_dvd_right (Cross.upto (by decide) hk)).odd_of_right

lemma odd_prod {f : ℕ → ℕ} (hk : 2 ≤ k)
    (hu : ∀ h ∈ rest k i, (f h).Coprime (Nat.lcmUpto k)) :
    Odd (∏ h ∈ rest k i, f h) := odd_of_unit hk (Nat.Coprime.prod_left hu)

lemma coefficient (hk : 2 ≤ k) (hm : n < m) :
    coef n m k * coef m n k ∣ Nat.lcmUpto k := by
  have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) (show 0 < k by omega)
  exact hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

theorem identity (hk : 2 ≤ k) (hm : n < m)
    (he : lcmInterval m k = lcmInterval n k) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    lhs k (coef n m k * coef m n k) (Z m n k) i j = rhs m n k i j (Z m n k i j) := by
  let z := Z m n k i j
  let r := ∏ l ∈ rest k j, Z m n k i l
  let c := ∏ h ∈ rest k i, Z m n k h j
  let a := low k (m+i)
  let b := low k (n+j)
  have hz : z.Coprime (Nat.lcmUpto k) := unit m n hi hj
  have hc : Odd c := odd_prod hk (fun _ hh => unit m n (mem_erase.mp hh).2 hj)
  have hr : Odd r := odd_prod hk (fun _ hl => unit m n hi (mem_erase.mp hl).2)
  have hzr : z.Coprime r := Nat.Coprime.prod_right fun l hl =>
    pair m n hi hj hi (mem_erase.mp hl).2 (by have := (mem_erase.mp hl).1; grind)
  have hzc : z.Coprime c := Nat.Coprime.prod_right fun h hh =>
    pair m n hi hj (mem_erase.mp hh).2 hj (by have := (mem_erase.mp hh).1; grind)
  have hrc : r.Coprime c := Nat.Coprime.prod_left fun l hl =>
    Nat.Coprime.prod_right fun h hh =>
      pair m n hi (mem_erase.mp hl).2 (mem_erase.mp hh).2 hj (by
        have := (mem_erase.mp hl).1
        grind)
  have hR : rough k (m+i) = z*r := (row he hi).trans (mul_prod_erase _ _ hj).symm
  have hC : rough k (n+j) = z*c := (col he hj).trans (mul_prod_erase _ _ hi).symm
  have sx := spec k (show 0 < m+i by have := mem_Ioc.mp hi; omega)
  have sy := spec k (show 0 < n+j by have := mem_Ioc.mp hj; omega)
  have ex : m+i = a * (z*r) := sx.1.trans (congrArg (a * ·) hR)
  have ey : n+j = b * (z*c) := sy.1.trans (congrArg (b * ·) hC)
  have middle := center hi hj (ex.trans (mul_left_comm a z r)) (ey.trans (mul_left_comm b z c))
    hz ((sx.2.1 z hz).mul_right hzr) ((dvd_mul_left _ _).trans (coefficient hk hm))
    ((exact_ratio m n k).mp he)
  have eq := cross a b (odd_of_unit hk hz) hr hc hzr hzc hrc
  rw [← ex, ← ey, mul_assoc (a*r) b c, middle] at eq
  unfold lhs rhs
  rw [axis_eq (m := m) _ (fun _ hh => odd_of_unit hk (unit m n (mem_erase.mp hh).2 hj))
      (fun _ hh => left_dvd m n (mem_erase.mp hh).2 hj),
    axis_eq (m := n) _ (fun _ hl => odd_of_unit hk (unit m n hi (mem_erase.mp hl).2))
      (fun _ hl => right_dvd m n hi (mem_erase.mp hl).2), hR, hC, ← eq]
  dsimp only [a, b, z, r, c]
  ac_rfl

end Erdos677.CrossMatrix
