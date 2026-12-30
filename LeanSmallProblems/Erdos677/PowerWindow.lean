module

public import LeanSmallProblems.Erdos677.PowerCofactor
public import LeanSmallProblems.Erdos677.PowerSelector
public import LeanSmallProblems.Erdos677.SlopeTransfer

/-!
# 真实区间上的任意深度斜率读数

用 h+1 表示精度。先约去顶层整数与带符号二项式的公因数，
使两个坐标在整个格包上都可逆。两区间不要求同值。
-/

@[expose] public section
namespace Erdos677.PowerWindow
open Finset PowerCofactor PowerSelector

def T (x n h : ℕ) := power (range (n+1)) (r x n) h
def V (x n h : ℕ) := weight (range (n+1)) (r x n) (w x n) h
def g (x n i : ℕ) := (PascalPeak.top x n : ℤ).gcd (signBin n i)
def a (x n i : ℕ) : ℤ := (PascalPeak.top x n : ℤ) / ↑(g x n i)
def b (x n i : ℕ) : ℤ := signBin n i / ↑(g x n i)

theorem first (x n : ℕ) : T x n 0 = ∑ i ∈ range (n+1), r x n i ∧ V x n 0 = 1 := by
  simp [T, V, power, weight, w, ReadBase.unit]

variable {x y n i j q : ℕ}

theorem reduced (x : ℕ) (hi : i ≤ n) :
    IsCoprime (a x n i) (b x n i) ∧ b x n i * r x n i = a x n i * w x n i := by
  have hg : 0 < g x n i := Int.gcd_pos_of_ne_zero_left _
    (Int.natCast_ne_zero.mpr (PascalPeak.top_pos x n).ne')
  refine ⟨Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg), ?_⟩
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
  unfold a b g
  rw [← mul_assoc, ← mul_assoc, Int.mul_ediv_cancel' (Int.gcd_dvd_right ..),
    Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), ratio x hi]

theorem read (h : ℕ) (hi : i ≤ n) (hd : q ∣ row x n i) :
    IsCoprime ((q : ℤ)^(h+1)) (a x n i) ∧ IsCoprime ((q : ℤ)^(h+1)) (b x n i) ∧
    IsCoprime ((q : ℤ)^(h+1)) (T x n h) ∧ IsCoprime ((q : ℤ)^(h+1)) (V x n h) ∧
    b x n i * T x n h ≡ a x n i * V x n h [ZMOD (q : ℤ)^(h+1)] := by
  have hi' : i ∈ range (n+1) := mem_range.mpr (by omega)
  have hd' := Int.natCast_dvd_natCast.mpr hd
  obtain ⟨hr, hw⟩ := units x hi
  have hr' := hr.of_isCoprime_of_dvd_left hd'
  have hw' := hw.of_isCoprime_of_dvd_left hd'
  have hrj : ∀ j ∈ range (n+1), j ≠ i → (q : ℤ) ∣ r x n j := fun j hj hne =>
    hd'.trans (off x hi (Nat.le_of_lt_succ (mem_range.mp hj)) hne.symm).1
  have hwj : ∀ j ∈ range (n+1), j ≠ i → (q : ℤ) ∣ w x n j := fun j hj hne =>
    hd'.trans (off x hi (Nat.le_of_lt_succ (mem_range.mp hj)) hne.symm).2
  obtain ⟨hab, he⟩ := reduced x hi
  have ha : a x n i ∣ r x n i := hab.dvd_mul_left_iff.mp (by rw [he]; exact dvd_mul_right ..)
  have hb : b x n i ∣ w x n i := hab.symm.dvd_mul_left_iff.mp (by rw [← he]; exact dvd_mul_right ..)
  exact ⟨(hr'.symm.of_isCoprime_of_dvd_left ha).symm.pow_left,
    (hw'.symm.of_isCoprime_of_dvd_left hb).symm.pow_left,
    power_coprime h hi' hrj hr', weight_coprime h hi' hrj hwj hr' hw',
    transfer h hi' hrj hwj he⟩

/-- 所有方向同时成立，包括约分前斜率分子分母都不互素于 q 的情形。 -/
theorem cell (h : ℕ) (u v : ℤ) (hi : i ≤ n) (hj : j ≤ n)
    (hx : q ∣ row x n i) (hy : q ∣ row y n j) :
    Int.gcd ((q : ℤ)^(h+1)) (u * (T x n h * V y n h) - v * (T y n h * V x n h)) =
    Int.gcd ((q : ℤ)^(h+1)) (u * (a x n i * b y n j) - v * (a y n j * b x n i)) := by
  obtain ⟨hax, hbx, htx, hvx, ex⟩ := read h hi hx
  obtain ⟨hay, hby, hty, hvy, ey⟩ := read h hj hy
  apply SlopeTransfer.gcd_eq (c := b x n i * a y n j)
    (m := a x n i * b y n j * (T y n h * V x n h))
    (hax.mul_right hby) (htx.mul_right hvy) (hay.mul_right hbx)
  · convert (ex.mul ey.symm).symm.dvd using 1
    ring
  · simp
  · ring_nf
    simp

end Erdos677.PowerWindow
