module

public import LeanSmallProblems.Erdos677.QuotientReal

/-!
# 两个位置的几何平均数与首项平衡

只知道首项多项式在两端异号，就能估计整个区间上的评价。
-/

@[expose] public section
namespace Erdos677.QuotientSpread
open QuotientReal

variable {a b l d u v t : ℝ} {k : ℕ}

theorem diff (hd : 0 < d) (hl : 0 ≤ l) (hu : 0 ≤ u) (hv : v ≤ l)
    (ht : u ≤ t) (ht' : t ≤ v) (hw : d * (v - u) ≤ l) (hc : 0 ≤ a) (ha : a ≤ l) (k : ℕ) :
    d*((v+a)^k - (t+a)^k) ≤ l * k * (2*l)^(k-1) := by
  have hh := abs_pow_sub_pow_le (v+a) (t+a) k
  rw [show v+a-(t+a) = v-t by ring,abs_of_nonneg (sub_nonneg.mpr ht'),
    abs_of_nonneg (show 0 ≤ v+a by linarith),abs_of_nonneg (show 0 ≤ t+a by linarith),
    max_eq_left (by linarith)] at hh
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hd.le).trans
  rw [← mul_assoc,← mul_assoc]
  have hm := (mul_le_mul_of_nonneg_left (show v-t ≤ v-u by linarith) hd.le).trans hw
  exact mul_le_mul (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg k))
    (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (pow_nonneg (by linarith) _) (by positivity)

theorem first (hd : 0 < d) (hl : 0 ≤ l) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l)
    (hu : 0 ≤ u) (hv : v ≤ l) (ht : u ≤ t) (ht' : t ≤ v) (hw : d * (v - u) ≤ l)
    (he : 0 ≤ h a b k u) (hf : h a b k v ≤ 0) :
    d * |h a b k t| ≤ l * (l * k * (2*l)^(k-1)) := by
  have hb' := ha.trans hab
  have h0 : 0 ≤ l * k * (2*l)^(k-1) := by positivity
  unfold h at he hf ⊢
  rw [← abs_of_nonneg hd.le,← abs_mul,abs_le]
  constructor
  · have hp := diff hd hl hu (ht'.trans hv) (le_refl u) ht
      ((mul_le_mul_of_nonneg_left (by linarith :
        t-u ≤ v-u) hd.le).trans hw) ha (hab.trans hb) k
    have hq := (mul_le_mul_of_nonneg_left hp hb').trans
      (mul_le_mul_of_nonneg_right hb h0)
    have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ u+b)
      (show u+b ≤ t+b by linarith) k) ha
    linarith [mul_le_mul_of_nonneg_left hr hd.le,mul_nonneg hd.le he]
  have hp := diff hd hl hu hv ht ht' hw ha (hab.trans hb) k
  have hq := (mul_le_mul_of_nonneg_left hp hb').trans (mul_le_mul_of_nonneg_right hb h0)
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ t+b)
    (show t+b ≤ v+b by linarith) k) ha
  linarith [mul_le_mul_of_nonneg_left hr hd.le,mul_nonpos_of_nonneg_of_nonpos hd.le hf]

theorem second (hl : 0 ≤ l) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l)
    (ht : 0 ≤ t) (ht' : t ≤ l) (k : ℕ) : |h a b k (-t)| ≤ 2 * l * l ^ k := by
  have hh (c : ℝ) (hc : 0 ≤ c) (hu : c ≤ l) : |-t+c| ≤ l :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hb' := ha.trans hab
  unfold h
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg ha,abs_of_nonneg hb',two_mul,add_mul]
  exact add_le_add (mul_le_mul (hab.trans hb) (pow_le_pow_left₀ (abs_nonneg _)
    (hh b hb' hb) _) (by positivity) hl) (mul_le_mul hb (pow_le_pow_left₀
      (abs_nonneg _) (hh a ha (hab.trans hb)) _) (by positivity) hl)

end Erdos677.QuotientSpread
