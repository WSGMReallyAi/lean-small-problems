module

public import LeanSmallProblems.Erdos677.Envelopes

/-!
# 部分失败时的高度限制

去掉系数顺序与全格通过假设，保留任意区域实际通过的素数幂。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Period Packets Signal Readout
open scoped Nat

variable {m n k : ℕ} {S : Finset (ℕ × ℕ)}

theorem promote (hk : 0 < k) (hm : n + k ≤ m) (hs : S ⊆ grid k)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k))
    (hq : max (coef n m k) (coef m n k) * Nat.lcmUpto k * (m + k) ^ k <
      score m n k S (coef n m k) (coef m n k) * (m + 1) ^ k) :
    lcmInterval m k = lcmInterval n k := by
  let Q := score m n k S (coef n m k) (coef m n k)
  let C := max (coef n m k) (coef m n k)
  have hh : C * (m + k) ^ k < (k - 1)! * Signal.total m n k * Q := by
    apply Nat.lt_of_mul_lt_mul_right (a := Nat.lcmUpto k)
    calc
      _ = C * Nat.lcmUpto k * (m + k) ^ k := by ring
      _ < Q * (m + 1) ^ k := hq
      _ ≤ Q * limit k (Signal.total m n k) := Nat.mul_le_mul_left _ hb
      _ = _ := by unfold limit; ring
  have he := (score_mod hs hk (coef n m k) (coef m n k)).eq_of_lt_of_lt
    ((Nat.mul_le_mul (le_max_left _ _) (prodI_le_pow m k)).trans_lt hh)
    ((Nat.mul_le_mul (le_max_right _ _)
      ((prodI_le_pow n k).trans (Nat.pow_le_pow_left (by omega) k))).trans_lt hh)
  apply (exact_ratio m n k).mpr
  rwa [mul_comm (prodI m k),mul_comm (prodI n k)]

theorem failure (hk : 0 < k) (hm : n + k ≤ m) (hs : S ⊆ grid k)
    (hf : ¬ fits m n k (grid k) (coef n m k) (coef m n k)) :
    limit k (Signal.total m n k) < (m + 1) ^ k ∨
    score m n k S (coef n m k) (coef m n k) * (m + 1) ^ k ≤
      max (coef n m k) (coef m n k) * Nat.lcmUpto k * (m + k) ^ k := by
  by_contra! h
  exact hf (necessary hk hm (promote hk hm hs h.1 h.2)).1.2

theorem high (hk : 0 < k) (hm : n + k ≤ m) (ht : 65 * k ≤ m + 1) :
    lcmInterval m k = lcmInterval n k ↔
    fits m n k (grid k) (coef n m k) (coef m n k) ∧
      (m + 1) ^ k ≤ limit k (Signal.total m n k) := by
  constructor
  · intro he
    have hh := necessary hk hm he
    exact ⟨hh.1.2,hh.2⟩
  rintro ⟨hf,hb⟩
  apply promote hk hm Subset.rfl hb
  rw [score_full hf]
  let L := Nat.lcmUpto k
  let C := max (coef n m k) (coef m n k)
  have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  have hl : C ≤ 4 ^ k := by
    apply le_trans _ (lcmUpto_le_four_pow k)
    exact max_le (Nat.le_of_dvd (Nat.lcmUpto_pos _)
      (((dvd_mul_right _ _).trans hd).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))
      (coef_le hk hm)
  have hw : 64 * k * (m + k) < (m + 1) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (m + 1) ht,Nat.mul_le_mul_left k ht]
  have h₁ := (Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k)
  have h₂ := lcmUpto_le_four_pow k
  apply Nat.lt_of_mul_lt_mul_left (a := (k - 1)! * L)
  calc
    _ ≤ (k ^ k * 4 ^ k) * (4 ^ k * 4 ^ k * (m + k) ^ k) :=
      Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl h₂))
    _ = (64 * k * (m + k)) ^ k := by simp only [← mul_pow]; ring
    _ < ((m + 1) ^ 2) ^ k := Nat.pow_lt_pow_left hw hk.ne'
    _ = (m + 1) ^ k * (m + 1) ^ k := by rw [sq,mul_pow]
    _ ≤ limit k (Signal.total m n k) * (m + 1) ^ k := Nat.mul_le_mul_right _ hb
    _ = _ := by unfold limit Signal.total L; ring

end Erdos677.Height
