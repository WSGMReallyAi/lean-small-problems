module

public import LeanSmallProblems.Erdos677.RayReadTransfer

/-!
# 用带权函数值的区间判定提升读数

设 P = u M^(2^j)。区间只容许一个倍数 P a 时，读数成功恰好给出精确函数值
M^(2^j) a。区间没有任何倍数时，读数必失败。允许区间位于零的任意一侧。
-/

@[expose] public section
namespace Erdos677.Ray

variable {S M x j u : ℕ} {F : Polynomial ℤ} {R L H : ℤ}
  (h : linearTail F S R) (hm : 0 < M) (hd : M ∣ S)
  (hx : M.Coprime x) (hr : M.Coprime R.natAbs) (hj : x < M ^ (2 ^ j))
  (hu : 0 < u) (hL : L ≤ (u : ℤ) * F.eval (x : ℤ)) (hH : (u : ℤ) * F.eval (x : ℤ) ≤ H)

include h hm hd hx hr hj hu

/-- 同时放大模数与函数值，保留全部读数信息。 -/
theorem linearTail.read_iff_weighted :
    (x : ℤ) = liftRead F ⟨M,R⟩ j ↔
      (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) ∣ (u : ℤ) * F.eval (x : ℤ) := by
  rw [h.read_iff hm hd hx hr hj, Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hu.ne')]

include hL hH

/-- 对任意整数商 a，区间内只允许相应倍数时，读数等价于精确指定函数值。 -/
theorem linearTail.read_iff_only_multiple (a : ℤ)
    (ha : ∀ b : ℤ, L ≤ (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * b →
      (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * b ≤ H → b = a) :
    (x : ℤ) = liftRead F ⟨M,R⟩ j ↔ F.eval (x : ℤ) = (↑(M ^ (2 ^ j) : ℕ) : ℤ) * a := by
  constructor
  · intro he
    obtain ⟨b,hb⟩ := (h.read_iff_weighted hm hd hx hr hj hu).mp he
    have hba := ha b (hL.trans_eq hb) (hb.symm.trans_le hH)
    rw [hba,Nat.cast_mul,mul_assoc] at hb
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hu.ne') hb
  · exact fun he ↦ (h.read_iff hm hd hx hr hj).mpr ⟨a,he⟩

/-- 已知区间落在第 a 个倍数的两个相邻倍数之间，便可确定读数成功时的商。 -/
theorem linearTail.read_iff_of_bounds (a : ℤ)
    (hl : (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * (a - 1) < L)
    (hh : H < (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * (a + 1)) :
    (x : ℤ) = liftRead F ⟨M,R⟩ j ↔ F.eval (x : ℤ) = (↑(M ^ (2 ^ j) : ℕ) : ℤ) * a := by
  apply h.read_iff_only_multiple hm hd hx hr hj hu hL hH a
  intro b hb hb'
  have h₁ := Int.lt_of_mul_lt_mul_left (hl.trans_le hb) (Int.natCast_nonneg _)
  have h₂ := Int.lt_of_mul_lt_mul_left (hb'.trans_lt hh) (Int.natCast_nonneg _)
  omega

/-- 加权余量绝对值严格小于加权模数时，成功读数恰好判定整数根。 -/
theorem linearTail.read_iff_zero_of_bounds
    (hl : -(↑(u * M ^ (2 ^ j) : ℕ) : ℤ) < L) (hh : H < (↑(u * M ^ (2 ^ j) : ℕ) : ℤ)) :
    (x : ℤ) = liftRead F ⟨M,R⟩ j ↔ F.eval (x : ℤ) = 0 := by
  simpa only [mul_zero] using h.read_iff_of_bounds hm hd hx hr hj hu hL hH 0
    (by rwa [zero_sub,mul_neg_one]) (by rwa [zero_add,mul_one])

/-- 无论区间的位置和符号如何，只要没有倍数就能排除读数。 -/
theorem linearTail.ne_read_of_no_multiple
    (hn : ∀ b : ℤ, L ≤ (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * b →
      (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * b ≤ H → False) :
    (x : ℤ) ≠ liftRead F ⟨M,R⟩ j := by
  intro he
  obtain ⟨b,hb⟩ := (h.read_iff_weighted hm hd hx hr hj hu).mp he
  exact hn b (hL.trans_eq hb) (hb.symm.trans_le hH)

/-- 整个区间严格介于相邻的两个倍数之间。取 a = 0 即正余量小于模数的情形。 -/
theorem linearTail.ne_read_of_gap (a : ℤ)
    (hl : (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * a < L)
    (hh : H < (↑(u * M ^ (2 ^ j) : ℕ) : ℤ) * (a + 1)) :
    (x : ℤ) ≠ liftRead F ⟨M,R⟩ j := by
  apply h.ne_read_of_no_multiple hm hd hx hr hj hu hL hH
  intro b hb hb'
  have h₁ := Int.lt_of_mul_lt_mul_left (hl.trans_le hb) (Int.natCast_nonneg _)
  have h₂ := Int.lt_of_mul_lt_mul_left (hb'.trans_lt hh) (Int.natCast_nonneg _)
  omega

/-- 只需余量落入正半轴上的第一个开区间，即可排除读数。 -/
theorem linearTail.ne_read_of_pos
    (hl : 0 < L) (hh : H < (↑(u * M ^ (2 ^ j) : ℕ) : ℤ)) :
    (x : ℤ) ≠ liftRead F ⟨M,R⟩ j :=
  h.ne_read_of_gap hm hd hx hr hj hu hL hH 0 (by rwa [mul_zero]) (by rwa [zero_add,mul_one])

end Erdos677.Ray
