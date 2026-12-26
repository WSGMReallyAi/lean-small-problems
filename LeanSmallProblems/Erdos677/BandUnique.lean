module

public import LeanSmallProblems.Erdos677.CenterProbe
public import LeanSmallProblems.Erdos677.QuadraticMean

/-!
# 在检验最小公倍数之前锁定唯一候选

候选只需满足中心分数的两条幂界、同余类与同一个非零常数的二次式。
前两项先确定斜率，最后一项确定尺度。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period

variable {m n X Y X' Y' k A B q r s : ℕ} {C : ℤ}

def SquareBounds (X Y A B k : ℕ) : Prop :=
  A * (X ^ 2) ^ k ≤ B * (Y ^ 2) ^ k ∧
    B * (Y ^ 2 - (k - 1) ^ 2) ^ k ≤ A * (X ^ 2) ^ k

theorem collision_bounds (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) :
    (coef m n k) ^ 2 ≤ 16 ^ k * (coef n m k) ^ 2 ∧
    SquareBounds (center m k) (center n k) ((coef n m k) ^ 2) ((coef m n k) ^ 2) k := by
  have hr := (exact_ratio m n k).mp he
  constructor
  · have hb := (Signal.coef_le hk hm).trans (lcmUpto_le_four_pow k)
    apply (Nat.pow_le_pow_left hb 2).trans
    rw [← pow_mul,mul_comm k, pow_mul]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (coef_pos _ _ _))
  constructor
  · have hn : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
    have h : coef n m k * center m k ^ k ≤ coef m n k * center n k ^ k := by
      apply Nat.le_of_mul_le_mul_right _ hn
      calc
        _ = coef n m k * (center m k ^ k * prodI n k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (center_power k (by omega : n ≤ m))
        _ = center n k ^ k * (prodI m k * coef n m k) := by ring
        _ = _ := by rw [hr]; ring
    have ht := Nat.pow_le_pow_left h 2
    simpa only [mul_pow,← pow_mul,mul_comm k 2] using ht
  · rw [← floorSq,floorSq_eq n hk]
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ (square_products n k).1
      _ = 4 ^ k * (prodI n k * coef m n k) ^ 2 := by ring
      _ = (coef n m k) ^ 2 * (4 ^ k * prodI m k ^ 2) := by rw [← hr]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (square_products m k).2

private lemma upper_four (hk : 0 < k) (ha : 0 < A) (hb : B ≤ 16 ^ k * A)
    (h : SquareBounds X Y A B k) : X ≤ 4 * Y := by
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ ≤ _ := h.1
    _ ≤ _ := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [mul_pow,mul_pow]; ring

private lemma cross_le (hk : 0 < k) (ha : 0 < A)
    (h : SquareBounds X Y A B k) (h' : SquareBounds X' Y' A B k) :
    X' ^ 2 * (Y ^ 2 - (k - 1) ^ 2) ≤ X ^ 2 * Y' ^ 2 := by
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = A * (X' ^ 2) ^ k * (Y ^ 2 - (k - 1) ^ 2) ^ k := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ h'.1
    _ = B * (Y ^ 2 - (k - 1) ^ 2) ^ k * (Y' ^ 2) ^ k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h.2
    _ = _ := by rw [mul_pow (X ^ 2),mul_assoc]

private lemma ordered (hk : 2 ≤ k) (hq : 4 * (k - 1) ^ 2 ≤ q)
    (hy : 2 * (k - 1) ≤ Y) (hh : Y' ≤ 2 * Y)
    (ha : 0 < A) (hb : B ≤ 16 ^ k * A) (h : SquareBounds X Y A B k)
    (h' : SquareBounds X' Y' A B k) (hxq : X ≡ X' [MOD 2 * q]) (hyq : Y ≡ Y' [MOD 2 * q]) :
    X' * Y ≤ X * Y' := by
  by_contra! ht
  have hk' : k - 1 < Y := by omega
  have hw := Nat.pow_lt_pow_left hk' (by decide : 2 ≠ 0)
  have hc := cross_le (by omega) ha h h'
  have hp : 0 < X' := Nat.pos_of_mul_pos_right ht.bot_lt
  have hu : 0 < X * Y' := by
    have hh' := (Nat.mul_pos (Nat.pow_pos hp : 0 < X' ^ 2) (Nat.sub_pos_of_lt hw)).trans_le hc
    rw [← mul_pow] at hh'
    by_contra! hx
    simp [show X * Y' = 0 by omega] at hh'
  have hd : 2 * q ∣ X' * Y - X * Y' := (Nat.modEq_iff_dvd' ht.le).mp (hxq.mul hyq.symm)
  have hj : X * Y' + 8 * (k - 1) ^ 2 ≤ X' * Y := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
    omega
  have ht' : X' ≤ 8 * Y := by have := upper_four (by omega) ha hb h'; omega
  have hl : (X' * Y) ^ 2 ≤ (X * Y') ^ 2 + X' ^ 2 * (k - 1) ^ 2 := by
    rw [Nat.mul_sub] at hc
    rw [mul_pow,mul_pow]
    omega
  have hhi : X' ^ 2 * (k - 1) ^ 2 ≤ X' * Y * (8 * (k - 1) ^ 2) := by
    linarith only [Nat.mul_le_mul_right (X' * (k - 1) ^ 2) ht']
  nlinarith only [Nat.mul_lt_mul_of_pos_right ht hu,Nat.mul_le_mul_left (X' * Y) hj,hl,hhi]

theorem conic_band_unique (hk : 2 ≤ k) (hq : 4 * (k - 1) ^ 2 ≤ q)
    (hy : 2 * (k - 1) ≤ Y) (hy' : 2 * (k - 1) ≤ Y') (hh : Y' ≤ 2 * Y) (hh' : Y ≤ 2 * Y')
    (ha : 0 < A) (hb : B ≤ 16 ^ k * A) (h : SquareBounds X Y A B k)
    (h' : SquareBounds X' Y' A B k) (hxq : X ≡ X' [MOD 2 * q]) (hyq : Y ≡ Y' [MOD 2 * q])
    (hc : (r : ℤ) * Y ^ 2 - (s : ℤ) * X ^ 2 = C)
    (hc' : (r : ℤ) * Y' ^ 2 - (s : ℤ) * X' ^ 2 = C)
    (hn : C ≠ 0) : X = X' ∧ Y = Y' := by
  have hxy := Nat.le_antisymm (ordered hk hq hy hh ha hb h h' hxq hyq)
    (ordered hk hq hy' hh' ha hb h' h hxq.symm hyq.symm)
  have he : ((X' : ℤ) * Y) ^ 2 = ((X : ℤ) * Y') ^ 2 := by exact_mod_cast congrArg (· ^ 2) hxy
  have hs : (Y : ℤ) ^ 2 = (Y' : ℤ) ^ 2 := by
    apply mul_left_cancel₀ hn
    linear_combination (Y' : ℤ) ^ 2 * hc - (Y : ℤ) ^ 2 * hc' - (s : ℤ) * he
  have hyy : Y = Y' := by
    have hh₁ : Y ^ 2 = Y' ^ 2 := by exact_mod_cast hs
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hh₁
  subst Y'
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < Y) hxy.symm,rfl⟩

end Erdos677.RatioGap
