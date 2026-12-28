module

public import LeanSmallProblems.Erdos677.ShiftGap
public import LeanSmallProblems.Erdos677.Joint
public import LeanSmallProblems.Erdos677.Period

/-!
# 真区间不会给出分子过小的比例 d (B - A) / (k (A + B))
-/

@[expose] public section
namespace Erdos677.ShiftRoot
open Recurrence Period

variable {m n k d A B a b : ℕ}

theorem tail {a b d K X w y z : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : 8 ≤ K)
    (hd : 2 * a ^ 2 * (K + 1) ≤ d) (hx : d < X)
    (hw : 0 < w) (hy : 0 < y) (hz : 0 ≤ z) (h : b * d ^ 2 = a * X + w)
    (h₁ : 3 * X * w + y = a * K * (d ^ 2 - 1)) (h₂ : 5 * X * y + z = (K - 3) * (d ^ 2 - 4) * w)
    (h₃ : 7 * X * z ≤ (K - 8) * (d ^ 2 - 9) * y) : False := by
  obtain ⟨hu,hx',hw'⟩ := ShiftGap.size ha hb hK hd hx hw h (by omega)
  have hd' : 9 ≤ d := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ a ^ 2 by nlinarith) (show 0 ≤ K + 1 by omega)
    linarith
  have hx₀ : 0 < X := by omega
  have hbound (l s t v u : ℤ) (hl : 0 ≤ l) (hs : 0 ≤ s) (ht : s ≤ d ^ 2)
      (hv : 0 < v) (h₀ : u * X * t ≤ (K - l) * (d ^ 2 - s) * v) :
      u * b * t < 2 * a * K * v := by
    have hp : (K - l) * (d ^ 2 - s) ≤ K * d ^ 2 := by
      exact (mul_le_mul_of_nonneg_right (by omega : K - l ≤ K) (sub_nonneg.mpr ht)).trans
        (mul_le_mul_of_nonneg_left (by omega) (by omega))
    apply lt_of_mul_lt_mul_left _ hx₀.le
    have hh := h₀.trans (mul_le_mul_of_nonneg_right hp hv.le)
    linarith only [mul_le_mul_of_nonneg_left hh (by omega : 0 ≤ b),
      mul_lt_mul_of_pos_right hu (show 0 < K * v by positivity)]
  have hh := hbound 3 4 y w 5 (by decide) (by decide) (by nlinarith) hw (by linarith only [h₂,hz])
  obtain ⟨hw₁,hy₁,h₄,h₅⟩ := ShiftGap.lock ha hb hK hx' hw' h hy h₁ hh
  refine ShiftGap.unlock ha hb hK hx' h hw₁ hy₁ h₄ h₅ hz h₂ ?_
  exact (hbound 8 9 z y 7 (by decide) (by decide) (by nlinarith) hy h₃).le

theorem exclude (hk : 3 ≤ k) (hab : A < B) (ha : 0 < a) (hb : 0 < b)
    (hs : a * k * (B + A) = b * d * (B - A)) (hd : 2 * a ^ 2 * k ^ 2 ≤ d) (n : ℕ) :
    prodI (n + d) k * A ≠ prodI n k * B := by
  intro he
  have hkm : n + k ≤ n + d := by
    have hn := Nat.mul_le_mul_right (k ^ 2) (show 1 ≤ 2 * a ^ 2 by nlinarith)
    nlinarith
  let X := center (n + d) n k
  let K : ℤ := (k : ℤ) ^ 2 - 1
  let D : ℤ := (B : ℤ) - A
  let w : ℤ := b * (d : ℤ) ^ 2 - a * X
  let y : ℤ := a * K * ((d : ℤ) ^ 2 - 1) - 3 * X * w
  let z : ℤ := (K - 3) * ((d : ℤ) ^ 2 - 4) * w - 5 * X * y
  let e := E (n + d) n k A B
  have hD : 0 < D := by unfold D; omega
  have ha' : 0 < (a : ℤ) := by omega
  have ht : (a : ℤ) * k * (B + A) = b * (d : ℤ) * D := by
    unfold D
    zify [hab.le] at hs
    exact hs
  have hm : ((n + d : ℕ) : ℤ) - n = d := by omega
  have hw : (a : ℤ) * e 1 = D * w := by
    unfold w e E
    rw [hm]
    change (a : ℤ) * err (k : ℤ) d X A B 1 = _
    simp only [err,f]
    unfold D at *
    linear_combination (d : ℤ) * ht
  have h₁ : K * ((d : ℤ) ^ 2 - 1) * D = 3 * X * e 1 + e 2 := by
    have hh := balance (n + d) n k A B 0
    rw [hm] at hh
    have hr : E (n + d) n k A B 0 = D := by simp [E,err,f,D]
    rw [hr] at hh
    norm_num [K,X,e] at hh ⊢
    exact hh
  have h₂ : (K - 3) * ((d : ℤ) ^ 2 - 4) * e 1 = 5 * X * e 2 + e 3 := by
    have hh := balance (n + d) n k A B 1
    rw [hm] at hh
    norm_num [K,X,e] at hh ⊢
    linear_combination hh
  have hy : (a : ℤ) * e 2 = D * y := by
    unfold y
    linear_combination -(a : ℤ) * h₁ - 3 * X * hw
  have hz : (a : ℤ) * e 3 = D * z := by
    unfold z
    linear_combination -(a : ℤ) * h₂ + (K - 3) * ((d : ℤ) ^ 2 - 4) * hw - 5 * X * hy
  have h₃ : 7 * X * e 3 ≤ (K - 8) * ((d : ℤ) ^ 2 - 9) * e 2 := by
    rcases hk.eq_or_lt with heq|hg
    · have hh : e 3 = 0 := by rw [show 3 = k from heq]; exact last_zero he
      rw [hh,show K - 8 = 0 by unfold K; rw [← heq]; norm_num]
      simp
    have hh := ratio_bound hkm hab he (j := 2) hg
    rw [hm] at hh
    norm_num [K,X,e] at hh ⊢
    linear_combination hh
  have hp₁ : 0 < e 1 := positive hkm hab he (by omega)
  have hp₂ : 0 < e 2 := positive hkm hab he (by omega)
  have hp₃ : 0 ≤ e 3 := by
    rcases hk.eq_or_lt with heq|hg
    · rw [heq]; exact (last_zero he).ge
    exact (positive hkm hab he hg).le
  apply tail (a := a) (b := b) (K := K) (X := X) (d := d) (w := w) (y := y) (z := z)
    (by omega) (by omega) (by unfold K; nlinarith [show (3 : ℤ) ≤ k by omega])
    (by unfold K; rw [sub_add_cancel]; exact_mod_cast hd) (by unfold X center; omega)
  · exact pos_of_mul_pos_right (hw ▸ mul_pos ha' hp₁ : 0 < D * w) hD.le
  · exact pos_of_mul_pos_right (hy ▸ mul_pos ha' hp₂ : 0 < D * y) hD.le
  · exact nonneg_of_mul_nonneg_right (hz ▸ mul_nonneg ha'.le hp₃ : 0 ≤ D * z) hD
  · unfold w; ring
  · unfold y; ring
  · unfold z; ring
  · apply le_of_mul_le_mul_left _ hD
    linear_combination mul_le_mul_of_nonneg_left h₃ ha'.le - 7 * X * hz +
      (K - 8) * ((d : ℤ) ^ 2 - 9) * hy

/-- 分子 a 可以取最简分子。这个障碍无需假设系数已经约分或来自真实损耗。 -/
theorem numerator (hk : 3 ≤ k) (hd : 0 < d) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B) :
    let c := (d * (B - A)).gcd (k * (B + A))
    d < 2 * (d * (B - A) / c) ^ 2 * k ^ 2 := by
  let c := (d * (B - A)).gcd (k * (B + A))
  have hu : 0 < d * (B - A) := mul_pos hd (by omega)
  have hv : 0 < k * (B + A) := mul_pos (by omega) (by omega)
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hu
  have h₁ : c * (d * (B - A) / c) = d * (B - A) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : c * (k * (B + A) / c) = k * (B + A) := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha : 0 < d * (B - A) / c := Nat.div_pos (Nat.gcd_le_left _ hu) hc
  have hb : 0 < k * (B + A) / c := Nat.div_pos (Nat.gcd_le_right _ hv) hc
  apply lt_of_not_ge
  intro h
  refine exclude hk hab ha hb ?_ h n he
  rw [mul_assoc,mul_assoc (k * (B + A) / c)]
  exact (show ∀ x y : ℕ, c * x = y → ∀ r s : ℕ, c * r = s → x * s = r * y from
    fun x y hx r s hr => by rw [← hx,← hr]; ring) _ _ h₁ _ _ h₂

theorem collision (hk : 3 ≤ k) (hd : k ≤ d)
    (he : lcmInterval (n + d) k = lcmInterval n k) :
    let A := coef n (n + d) k
    let B := coef (n + d) n k
    let c := (d * (B - A)).gcd (k * (B + A))
    d < 2 * (d * (B - A) / c) ^ 2 * k ^ 2 :=
  numerator hk (by omega) (strict (by omega) (by omega) he) ((exact_ratio _ _ _).mp he)

end Erdos677.ShiftRoot
