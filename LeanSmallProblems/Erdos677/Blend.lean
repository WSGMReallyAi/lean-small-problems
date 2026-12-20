module

public import LeanSmallProblems.Erdos677.WindowHeight

/-!
# 两个方向的联合高度界

可保留系数差的任意下界，也可把两侧的窗口要求按任意非负权一起加入。
-/

@[expose] public section
namespace Erdos677.Height
open Period Coupled Recurrence Reflect Diagonal Signal Packets

lemma quadratic {p q R r S D T : ℤ}
    (hq : 0 ≤ q) (hR : 0 ≤ R) (hr : 0 ≤ r) (hrd : r ≤ D)
    (h : R + q * D ≤ p * S) (ht : S ^ 2 ≤ D ^ 2 + 4 * T)
    (hc : p ^ 2 ≤ q ^ 2 ∨ r = D) :
    (R + q * r) ^ 2 ≤ (r ^ 2 + 4 * T) * p ^ 2 := by
  have h₁ := pow_le_pow_left₀ (add_nonneg hR (mul_nonneg hq (hr.trans hrd))) h 2
  rw [mul_pow] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg p))
  have h₃ : 0 ≤ (q ^ 2 - p ^ 2) * (D ^ 2 - r ^ 2) := by
    rcases hc with hc|rfl
    · exact mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (pow_le_pow_left₀ hr hrd _))
    · simp
  nlinarith only [h₂,h₃,mul_nonneg (mul_nonneg hR hq) (sub_nonneg.mpr hrd)]

def load (m n k d X : ℕ) (u v : ℤ) :=
  u * needE m n k d X (coef n m k) (coef m n k) +
  v * needF m n k d X (coef n m k) (coef m n k)

theorem blend {m n k d X : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 2 ≤ k) (hd : k < d) (he : lcmInterval m k = lcmInterval n k)
    {u v p q r : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : p + q = u * (k * (d : ℤ) + X) + v * (-1) ^ k * (k * (X : ℤ) + d))
    (hb : p - q = u * (k * (d : ℤ) - X) + v * (k * (X : ℤ) - d))
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hrd : r ≤ (coef m n k : ℤ) - coef n m k)
    (hc : p ^ 2 ≤ q ^ 2 ∨ r = (coef m n k : ℤ) - coef n m k) :
    (load m n k d X u v + q * r) ^ 2 ≤ (r ^ 2 + 4 * (budget k d X : ℤ)) * p ^ 2 := by
  let A : ℤ := coef n m k
  let B : ℤ := coef m n k
  have hs := strict (by omega) (by omega) he
  have hh := lower hm hx hk hd (coef_pos n m k) hs ((exact_ratio m n k).mp he)
  apply quadratic (S := A+B) hq (by unfold load; positivity) hr hrd _ _ hc
  · have h := add_le_add (mul_le_mul_of_nonneg_left hh.1 hu)
      (mul_le_mul_of_nonneg_left hh.2 hv)
    refine (add_le_add h (le_refl _)).trans_eq ?_
    simp only [E,F,err,f,show center m n k = X by unfold center; omega,
      show (m : ℤ) - n = d by omega]
    unfold A B
    linear_combination -(coef n m k : ℤ) * ha - (coef m n k : ℤ) * hb
  · have hl : A * B ≤ (budget k d X : ℤ) := by
      unfold A B
      exact_mod_cast Nat.le_of_dvd (budget_pos k d X) (squeeze hm hx (by omega) (by omega))
    change (A+B)^2 ≤ (B-A)^2 + _
    nlinarith only [hl]

end Erdos677.Height
