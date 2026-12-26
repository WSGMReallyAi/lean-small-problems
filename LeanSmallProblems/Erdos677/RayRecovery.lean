module

public import LeanSmallProblems.Erdos677.RayBound
public import LeanSmallProblems.Erdos677.CrossPeriod
public import LeanSmallProblems.Erdos677.Gcd

/-!
# 从中心分数和周期类一次恢复所有高度的候选

以 y² 取同余。误差区间严格短于相邻两个周期因子的乘积。
用二分得到下端，再向上移至所需的剩余类，之后只取一次整数平方根。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {p q k a b m n A B g h : ℕ}

theorem period_size (hk : 3 ≤ k) : (k - 1) * (k - 2) ≤ Nat.lcmUpto (k - 1) := by
  have hc : (k - 2).Coprime (k - 1) := by
    rw [show k - 1 = k - 2 + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (by simp)
  apply Nat.le_of_dvd (Nat.lcmUpto_pos _)
  exact hc.symm.mul_dvd_of_dvd_of_dvd (Cross.upto (by omega) le_rfl)
    (Cross.upto (by omega) (by omega))

def squareAt (p q k A B h r : ℕ) :=
  firstAt (q ^ 2 * first p q k A B) r h

theorem recover_square (hk : 3 ≤ k) (hm : n < m) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hw : 2 * (k - 1) * (k - 2) ≤ 3 * h) {r : ℕ} (hr : center n k ^ 2 ≡ r [MOD h]) :
    squareAt p q k A B h r = center n k ^ 2 := by
  have hh : 0 < h := by
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < k - 1))
      (by omega : 0 < k - 2)
    omega
  obtain ⟨hu,hl⟩ := bracket hk hm ha he hx hy
  have ht : q ^ 2 * first p q k A B ≤ center n k ^ 2 := by
    rw [hy,mul_pow]
    exact Nat.mul_le_mul_left _ hu
  unfold squareAt
  obtain ⟨h₁,h₂,h₃⟩ := firstAt_spec (q ^ 2 * first p q k A B) r hh
  apply Nat.le_antisymm (h₃ _ ht hr)
  apply (hr.trans h₂.symm).le_of_lt_add
  rw [mul_assoc 3] at hl
  omega

/-- 只以中心分数和周期代表元为输入。 -/
def target (p q k a b : ℕ) :=
  squareAt p q k (coef b a k) (coef a b k) (Nat.lcmUpto (k - 1)) (center b k ^ 2)

def scale (p q k a b : ℕ) := (target p q k a b).sqrt / q

def decode (p q k a b : ℕ) : ℕ × ℕ :=
  let g := scale p q k a b
  ((p * g - k - 1) / 2, (q * g - k - 1) / 2)

def onRay (p q k a b m n : ℕ) : Prop :=
  n + k ≤ m ∧ m ≡ a [MOD Nat.lcmUpto (k - 1)] ∧ n ≡ b [MOD Nat.lcmUpto (k - 1)] ∧
  ∃ g, center m k = p * g ∧ center n k = q * g

theorem recover (hk : 3 ≤ k) (hf : onRay p q k a b m n)
    (he : lcmInterval m k = lcmInterval n k) :
    target p q k a b = center n k ^ 2 ∧ decode p q k a b = (m, n) := by
  obtain ⟨hm,h₁,h₂,g,hx,hy⟩ := hf
  obtain ⟨hA,hB⟩ := common_coef (dvd_refl _) h₁ h₂
  have hr := (exact_ratio m n k).mp he
  rw [hA,hB] at hr
  have hw := period_size hk
  have hi : 2 * (k - 1) * (k - 2) ≤ 3 * Nat.lcmUpto (k - 1) := by
    rw [mul_assoc]; omega
  have hc : center n k ≡ center b k [MOD Nat.lcmUpto (k - 1)] :=
    ((h₂.mul_left 2).add_right k).add_right 1
  have hu := recover_square hk (by omega : n < m) (coef_pos _ _ _) hr hx hy hi (hc.pow 2)
  have hq : 0 < q := Nat.pos_of_mul_pos_right
    (show 0 < q * g by rw [← hy]; unfold center; omega)
  have hg : scale p q k a b = g := by
    unfold scale target
    rw [hu,Nat.sqrt_eq',hy,Nat.mul_div_cancel_left _ hq]
  refine ⟨hu,?_⟩
  simp only [decode,hg,← hx,← hy,center,Prod.mk.injEq]
  omega

theorem nonsquare (hk : 3 ≤ k) (hf : onRay p q k a b m n)
    (hs : ¬ IsSquare (target p q k a b)) : lcmInterval m k ≠ lcmInterval n k := by
  intro he
  apply hs
  rw [(recover hk hf he).1]
  exact ⟨_,pow_two _⟩

theorem coordinate_test (hk : 3 ≤ k) (hf : onRay p q k a b m n)
    (hb : decode p q k a b ≠ (m, n)) : lcmInterval m k ≠ lcmInterval n k :=
  fun he ↦ hb (recover hk hf he).2

end Erdos677.Ray
