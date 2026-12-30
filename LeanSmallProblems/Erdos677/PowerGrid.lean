module

public import LeanSmallProblems.Erdos677.PowerStop
public import LeanSmallProblems.Erdos677.PowerWindow
public import LeanSmallProblems.Erdos677.Distribution
public import LeanSmallProblems.Erdos677.Signal

/-!
# 全表和任意删格后的精度公式

采用 Packets.grid 的正向下标。m=h + 1，令 S 为任意保留格集。
-/

@[expose] public section
namespace Erdos677.PowerGrid
open PowerCofactor PowerWindow Packets Finset

variable {x y n : ℕ} {S : Finset (ℕ × ℕ)}

def value (x y n h : ℕ) (u v : ℤ) : ℕ :=
  (u * (T x n h * V y n h) - v * (T y n h * V x n h)).natAbs

def coeff (x y n : ℕ) (u v : ℤ) (z : ℕ × ℕ) : ℕ :=
  (u * (a x n (n + 1 - z.1) * b y n (n + 1 - z.2)) -
   v * (a y n (n + 1 - z.2) * b x n (n + 1 - z.1))).natAbs

def agree (x y n h : ℕ) (u v : ℤ) (S : Finset (ℕ × ℕ)) :=
  Nat.gcd ((∏ z ∈ S, packet x y (n + 1) z)^(h + 1)) (value x y n h u v)

theorem row_dvd {z : ℕ × ℕ} {i : ℕ} (hi : i ∈ Ioc 0 (n + 1)) {X : ℕ}
    (hc : Packets.cell x y z ∣ X + i) :
    packet x y (n + 1) z ∣ row X n (n + 1 - i) := by
  rw [mem_Ioc] at hi
  unfold row ReadLocal.part
  rw [show X + n + 1 - (n + 1 - i) = X + i by omega]
  apply (Packets.outside_iff (Nat.lcmUpto_pos (n + 1))).mpr
  apply hc.trans
  exact ((MirrorCost.iff_mul (x := X + i) (Nat.lcmUpto_pos n)).mp (dvd_refl _)).trans
    (Nat.mul_dvd_mul_right (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ n)) _)

theorem exact_product (hs : S ⊆ grid (n + 1)) (x y h : ℕ) (u v : ℤ) :
    agree x y n h u v S =
    ∏ z ∈ S, Nat.gcd (packet x y (n + 1) z ^ (h + 1)) (coeff x y n u v z) := by
  have hh : (↑S : Set (ℕ × ℕ)).Pairwise (fun z w =>
      (packet x y (n + 1) z ^ (h + 1)).Coprime (packet x y (n + 1) w ^ (h + 1))) :=
    fun _ hz _ hw he => ((Packets.coprime x y le_rfl (hs hz) (hs hw) he).pow_left _).pow_right _
  rw [agree, ← prod_pow, Distribution.gcd_product hh]
  apply prod_congr rfl
  intro z hz
  obtain ⟨hi, hj⟩ := mem_product.mp (hs hz)
  have hx := row_dvd (x := x) (y := y) (z := z) (X := x) hi (Nat.gcd_dvd_left ..)
  have hy := row_dvd (x := x) (y := y) (z := z) (X := y) hj (Nat.gcd_dvd_right ..)
  rw [mem_Ioc] at hi hj
  simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
    value, coeff] using PowerWindow.cell h u v (by omega) (by omega) hx hy

theorem limit_dvd (hs : S ⊆ grid (n + 1)) (x y h : ℕ) (u v : ℤ) :
    agree x y n h u v S ∣ agree x y n 0 u v S ^ (h + 1) := by
  rw [exact_product hs, exact_product hs, ← prod_pow]
  refine prod_dvd_prod_of_dvd _ _ fun z hz => ?_
  simpa using PowerStop.limit_dvd (packet_pos x y (n + 1) (hs hz)).ne' (h + 1) (coeff x y n u v z)

theorem eventual (hs : S ⊆ grid (n + 1)) (x y h : ℕ) (u v : ℤ)
    (hm : ∀ z ∈ S, Nat.log 2 (coeff x y n u v z) ≤ h + 1) :
    agree x y n (h + 1) u v S = agree x y n h u v S *
      ∏ z ∈ S, if coeff x y n u v z = 0 then packet x y (n + 1) z else 1 := by
  rw [exact_product hs, exact_product hs]
  exact PowerStop.prod_step S _ _ (fun _ hz => (packet_pos x y (n + 1) (hs hz)).ne') hm

/-- 同值时的原始一致量，涵盖任意系数。 -/
theorem initial (he : lcmInterval x (n + 1) = lcmInterval y (n + 1)) (u v : ℤ) :
    agree x y n 0 u v (grid (n + 1)) =
      Nat.gcd (lcmInterval x (n + 1) / Nat.lcmUpto (n + 1))
        (u * (∑ i ∈ range (n + 1), r x n i) - v * (∑ i ∈ range (n + 1), r y n i)).natAbs := by
  rw [agree, Packets.total le_rfl (dvd_of_eq he),
    Nat.gcd_eq_right (Signal.base_dvd _ _), value,
    (first x n).1, (first y n).1, (first x n).2, (first y n).2]
  simp

end Erdos677.PowerGrid
