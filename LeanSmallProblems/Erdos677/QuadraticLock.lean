module

public import LeanSmallProblems.Erdos677.QuadraticMean
public import LeanSmallProblems.Erdos677.QuadraticProbe

/-!
# 从周期代表元恢复二次曲线

二次修正量模 12q 的值由起点模 q 决定。移位 k²−1 后，
长度小于 12q 的区间内至多有一个正代表元，且所得二次曲线的常数项不为零。
-/

@[expose] public section
namespace Erdos677.RatioGap
variable {m n k a b q r s : ℕ}

def squareMark (a b k q r s : ℕ) :=
  ((((r * adj b k + (k ^ 2 - 1) : ℕ) : ℤ) - ↑(s * adj a k)) % ↑(12 * q : ℕ)).toNat

def conicConst (a b k q r s : ℕ) : ℤ :=
  ((squareMark a b k q r s : ℤ) + ((r : ℤ) - s - 1) * ↑(k ^ 2 - 1 : ℕ)) / 3

theorem adj_mod (hk : 0 < k) (hm : m ≡ a [MOD q]) : adj m k ≡ adj a k [MOD 12 * q] := by
  rw [adj_eq m hk,adj_eq a hk]
  exact (((hm.pow 2).mul_left' 12).add ((hm.mul_left' 12).mul_right (k+1))).add_right _

theorem adj_add (n k : ℕ) : adj n k + (k ^ 2 - 1) = 3 * center n k ^ 2 := by
  have ht := Nat.pow_le_pow_left (show k ≤ center n k by unfold center; omega) 2
  exact Nat.sub_add_cancel (by omega)

theorem square_lock (hk : 2 ≤ k) (hq : 29 * k ^ 2 ≤ q)
    (hma : m ≡ a [MOD q]) (hnb : n ≡ b [MOD q])
    (hl : s * adj m k < r * adj n k + (k ^ 2 - 1))
    (hu : r * adj n k < s * adj m k + 343 * k ^ 2) :
    0 < squareMark a b k q r s ∧ squareMark a b k q r s < 344 * k ^ 2 ∧
    r * adj n k + (k ^ 2 - 1) = s * adj m k + squareMark a b k q r s := by
  have h₁ := ((adj_mod (by omega : 0 < k) hnb).mul_left r).add_right (k ^ 2 - 1)
  have h₂ := (adj_mod (by omega : 0 < k) hma).mul_left s
  have hr := (Int.natCast_modEq_iff.mpr h₁).sub (Int.natCast_modEq_iff.mpr h₂)
  unfold Int.ModEq at hr
  unfold squareMark
  rw [← hr,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem conic_eq (he : r * adj n k + (k ^ 2 - 1) = s * adj m k + squareMark a b k q r s) :
    (r : ℤ) * center n k ^ 2 - (s : ℤ) * center m k ^ 2 = conicConst a b k q r s := by
  have hx := congrArg (s * ·) (adj_add m k)
  have hy := congrArg (r * ·) (adj_add n k)
  zify at hx hy he
  have hh : (squareMark a b k q r s : ℤ) + ((r : ℤ) - s - 1) * ↑(k ^ 2 - 1 : ℕ) =
      3 * ((r : ℤ) * center n k ^ 2 - (s : ℤ) * center m k ^ 2) := by
    linarith only [hx,hy,he]
  rw [conicConst,hh]
  omega

theorem conic_ne (hn : n < m) (hs : 0 < s) (hp : 0 < squareMark a b k q r s)
    (he : r * adj n k + (k ^ 2 - 1) = s * adj m k + squareMark a b k q r s) :
    conicConst a b k q r s ≠ 0 := by
  intro h
  have ht := conic_eq he
  rw [h,sub_eq_zero] at ht
  have h₀ : r * center n k ^ 2 = s * center m k ^ 2 := by exact_mod_cast ht
  have hh : s < r := Nat.lt_of_mul_lt_mul_right (a := center n k ^ 2) (by
    rw [h₀]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left
      (show center n k < center m k by unfold center; omega) (by decide)) hs)
  have h₁ := congrArg (s * ·) (adj_add m k)
  have h₂ := congrArg (r * ·) (adj_add n k)
  have h₃ := Nat.mul_le_mul_right (k ^ 2 - 1) hh
  linarith only [h₀,he,h₁,h₂,h₃,hp]

end Erdos677.RatioGap
