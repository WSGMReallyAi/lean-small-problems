module

public import LeanSmallProblems.Erdos677.RaySolve

/-!
# 高处仅由周期系数和中心分母反解两个起点

利用相邻平方数的间距。即使不知道周期代表元，只要较小中心至少为
3(k-1)²，分子与共同尺度都由 k、A、B、q 决定。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k m n p q g A B : ℕ}

def ceilRoot (t : ℕ) := (t - 1).sqrt + 1

private lemma round {t : ℕ} (hg : 0 < g) (hu : t ≤ g ^ 2)
    (hl : (g - 1) ^ 2 < t) : ceilRoot t = g := by
  have h₁ : (t - 1).sqrt < g := Nat.sqrt_lt.mpr (by rw [← pow_two]; omega)
  have h₂ : g - 1 ≤ (t - 1).sqrt := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
  unfold ceilRoot
  omega

/-- 在平方间距超过弦线误差时，尺度取上整平方根。 -/
theorem scale_round (hk : 3 ≤ k) (hm : n < m) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hw : 2 * (k - 1) * (k - 2) ≤ 3 * q ^ 2 * (2 * g - 1)) :
    ceilRoot (first p q k A B) = g := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < q * g by rw [← hy]; unfold center; omega)
  obtain ⟨hu,hl⟩ := bracket hk hm ha he hx hy
  apply round hg hu
  by_contra! ht
  have hd : g ^ 2 = (g - 1) ^ 2 + (2 * g - 1) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hg
    rw [show 1 + d - 1 = d by omega,show 2 * (1 + d) - 1 = 2 * d + 1 by omega]
    ring
  rw [hy,mul_pow,← mul_assoc,hd,mul_add] at hl
  have := Nat.mul_le_mul_left (3 * q ^ 2) ht
  omega

def highPoint (q k A B : ℕ) : ℕ × ℕ :=
  let p := numerator q k A B
  let g := ceilRoot (first p q k A B)
  ((p * g - k - 1) / 2, (q * g - k - 1) / 2)

theorem direct (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : 3 * (k - 1) ^ 2 ≤ center n k) :
    numerator q k (coef n m k) (coef m n k) = p ∧
    ceilRoot (first p q k (coef n m k) (coef m n k)) = g := by
  have h₀ : 0 < k := by omega
  have hy' : 0 < q * g := by rw [← hy]; unfold center; omega
  have hg := Nat.pos_of_mul_pos_left hy'
  have hq := Nat.pos_of_mul_pos_right hy'
  have hp := center_le_four h₀ hm (dvd_of_eq he)
  rw [hx,hy,← mul_assoc] at hp
  have hr := (exact_ratio _ _ _).mp he
  have hp' : q ≤ p := Nat.le_of_mul_le_mul_right
    (by rw [← hx,← hy]; unfold center; omega) hg
  have hl := leading hp' (true_cross hk (by omega : n < m) (coef_pos _ _ _) hr hx hy)
  have hu := (collision_bounds h₀ hm he).2.2
  rw [hx,hy] at hu
  rw [hy] at ht
  constructor
  · exact numerator_eq hq hg (Nat.le_of_mul_le_mul_right hp hg)
      (ht.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) g))) hl hu
  · apply scale_round hk (by omega) (coef_pos _ _ _) hr hx hy
    have hw := Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) q)
      (show g ≤ 2 * g - 1 by omega)
    have hs := Nat.mul_le_mul_left (k - 1) (show k - 2 ≤ k - 1 by omega)
    linarith only [hs,ht,hw,Nat.zero_le ((k - 1) ^ 2)]

theorem high_eq (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (ht : 3 * (k - 1) ^ 2 ≤ center n k) :
    highPoint (denominator m n k) k (coef n m k) (coef m n k) = (m, n) := by
  have hx := (Nat.div_mul_cancel (Nat.gcd_dvd_left (center m k) (center n k))).symm
  have hy := (Nat.div_mul_cancel (Nat.gcd_dvd_right (center m k) (center n k))).symm
  obtain ⟨hp,hg⟩ := direct hk hm he hx hy ht
  simp only [highPoint,denominator,hp,hg,← hx,← hy,Prod.mk.injEq]
  unfold center
  omega

theorem high_unique {m' n' : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (ht : 3 * (k - 1) ^ 2 ≤ center n k) (ht' : 3 * (k - 1) ^ 2 ≤ center n' k)
    (hq : denominator m n k = denominator m' n' k)
    (ha : coef n m k = coef n' m' k) (hb : coef m n k = coef m' n' k) :
    m = m' ∧ n = n' := by
  have h := high_eq hk hm he ht
  rw [hq,ha,hb,high_eq hk hm' he' ht'] at h
  exact Prod.mk.inj h.symm

theorem high_reject (hk : 3 ≤ k) (hm : n + k ≤ m)
    (ht : 3 * (k - 1) ^ 2 ≤ center n k)
    (hbad : highPoint (denominator m n k) k (coef n m k) (coef m n k) ≠ (m, n)) :
    lcmInterval m k ≠ lcmInterval n k := fun h ↦ hbad (high_eq hk hm h ht)

end Erdos677.Ray
