module

public import LeanSmallProblems.Erdos677.AbcCenter
public import Mathlib.RingTheory.Radical.NatInt

/-!
# 中心三元组的根基上界

把双倍中心的公共因子抽出，剩余高度与根基之间留出该公共因子的平方。
本文件的三元组构造和质量不等式均不需要外部输入。
-/

@[expose] public section
namespace Erdos677.AbcQuality
open Period RatioGap UniqueFactorizationMonoid
variable {m n k p q g A B a b c d : ℕ}

def price (k : ℕ) := 4 * Nat.lcmUpto k * (k * (k - 1) ^ 2)

lemma strip (hp : 0 < p) (hA : 0 < A) (h : a ∣ A * p ^ k) : radical a ∣ A * p :=
  (radical_dvd_radical h (by positivity)).trans (radical_mul_dvd.trans
    (mul_dvd_mul radical_dvd_self (radical_pow_dvd.trans radical_dvd_self)))

lemma reduce (hg : 0 < g) (hp : 0 < p) (hq : 0 < q)
    (hA : 0 < A) (hB : 0 < B) (hc : a.Coprime c)
    (ha : A * (p * g) ^ k = a * d) (hb : B * (q * g) ^ k = c * d) :
    radical (a * b * c) ∣ A * B * p * q * b := by
  have eq : a * (B * q^k) = c * (A * p^k) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg (n := k))
    rw [mul_assoc, mul_assoc B, ← mul_pow, hb, mul_assoc c, mul_assoc A, ← mul_pow, ha]
    ac_rfl
  have h₁ : a ∣ A * p^k := hc.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right _ _)
  have h₂ : c ∣ B * q^k := hc.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_right _ _)
  rw [show A * B * p * q * b = A*p*b*(B*q) by ring]
  exact radical_mul_dvd.trans (mul_dvd_mul
    (radical_mul_dvd.trans (mul_dvd_mul (strip hp hA h₁) radical_dvd_self)) (strip hq hB h₂))

lemma core (hy : 0 < q * g) (hxy : p * g ≤ 4 * (q * g))
    (hab : A * B ≤ Nat.lcmUpto k)
    (hr : radical (a * b * c) ∣ A * B * p * q * b)
    (hpos : 0 < A * B * p * q * b) (hgap : b * (q * g) ^ 2 ≤ c * (k * (k - 1) ^ 2)) :
    radical (a * b * c) * g^2 ≤ price k * c := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hy (n := 2))
  calc
    _ ≤ A * B * p * q * b * g^2 * (q * g) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hr))
    _ = A*B * (p*g) * (q*g) * (b * (q * g) ^ 2) := by ring
    _ ≤ Nat.lcmUpto k * (4 * (q*g)) * (q*g) * (c * (k * (k - 1) ^ 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hab hxy)) hgap
    _ = _ := by unfold price; ring

theorem quality (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ a.Coprime b ∧
      a * (coef m n k * center n k ^ k) = c * (coef n m k * center m k ^ k) ∧
      c ≤ Nat.lcmUpto k * (2*m)^k ∧ radical (a * b * c) * g^2 ≤ price k * c := by
  let A := coef n m k
  let B := coef m n k
  have hA : 0 < A := coef_pos ..
  have hB : 0 < B := coef_pos ..
  have hx' : 0 < center m k := by unfold center; omega
  have hy' : 0 < center n k := by unfold center; omega
  have hp : 0 < p := Nat.pos_of_mul_pos_right (hx ▸ hx' : 0 < p * g)
  have hq : 0 < q := Nat.pos_of_mul_pos_right (hy ▸ hy' : 0 < q * g)
  have hg : 0 < g := Nat.pos_of_mul_pos_left (hy ▸ hy' : 0 < q * g)
  have hab : A * B ≤ Nat.lcmUpto k := by
    have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) (show 0 < k by omega)
    exact Nat.le_of_dvd (Nat.lcmUpto_pos _) (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  have hh : A * center m k ^ k < B * center n k ^ k :=
    Ray.budget_power_gap hk hm he (mul_one _).symm (mul_one _).symm le_rfl
  obtain ⟨a,b,c,d,ha,hb,heq,hcop,hd,ea,ec⟩ :=
    AbcCenter.primitive (by positivity : 0 < A * center m k ^ k) hh
  have hr : radical (a * b * c) ∣ A * B * p * q * b := by
    have hc : a.Coprime c := by rw [← heq]; simpa using hcop
    exact reduce hg hp hq hA hB hc (by rw [← hx]; exact ea) (by rw [← hy]; exact ec)
  have ht := AbcCenter.gap (by omega) ((exact_ratio m n k).mp he) hh
  have hw : b * (q * g) ^ 2 ≤ c * (k * (k - 1) ^ 2) := by
    change (B * center n k ^ k - A * center m k ^ k) * _ ≤ B * center n k ^ k * _ at ht
    rw [ec, ea, ← heq, add_mul, Nat.add_sub_cancel_left, ← add_mul, heq, hy] at ht
    apply Nat.le_of_mul_le_mul_right _ hd
    convert ht using 1 <;> ac_rfl
  have hu := center_le_four (by omega) hm he.dvd
  rw [hx, hy] at hu
  refine ⟨a, b, c, ha, hb, heq, hcop, ?_, ?_, core (by omega) hu hab hr (by positivity) hw⟩
  · change a * (B * center n k ^ k) = c * (A * center m k ^ k)
    rw [ec, ea]
    ac_rfl
  apply (Nat.le_mul_of_pos_right c hd).trans
  rw [← ec]
  exact Nat.mul_le_mul ((Nat.le_mul_of_pos_left B hA).trans hab)
    (Nat.pow_le_pow_left (by unfold center; omega) k)

end Erdos677.AbcQuality
