module

public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 既约方向的加权间距

将 v/u 放大到 (m+k)v/u−n。每个分数的费用由它和前一分数之间的距离支付，
最左边的分数只用 u≥2。对任意子族有效。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset

variable {m n k h : ℕ} {z w : ℕ × ℕ} {S : Finset (ℕ × ℕ)}

/-- 剩余的大公因数只可能出现在满足这些限制的方向。 -/
structure Valid (m n k h : ℕ) (z : ℕ × ℕ) : Prop where
  two : 2 ≤ z.1
  reduced : z.1.Coprime z.2
  bound : h * z.1 ≤ m + k
  left : n * z.1 ≤ (m + k) * z.2
  right : (m + k) * z.2 ≤ (n + 2*k) * z.1

def cost (k : ℕ) (z : ℕ × ℕ) := (k - 1) / z.1 + 1

noncomputable def coord (m n k : ℕ) (z : ℕ × ℕ) : ℝ :=
  ((m : ℝ) + k) * z.2 / z.1 - n

theorem located (hz : Valid m n k h z) :
    0 ≤ coord m n k z ∧ coord m n k z ≤ 2 * k := by
  have ht := hz.two
  have hu : (0 : ℝ) < z.1 := by exact_mod_cast (by omega : 0 < z.1)
  unfold coord
  rw [sub_nonneg,le_div_iff₀ hu,sub_le_iff_le_add,add_comm (2 * (k : ℝ)),div_le_iff₀ hu]
  exact ⟨by exact_mod_cast hz.left, by exact_mod_cast hz.right⟩

theorem space (hk : 0 < k) (hz : Valid m n k h z) (hw : Valid m n k h w)
    (hne : w ≠ z) (hle : coord m n k w ≤ coord m n k z) :
    (h : ℝ) ≤ (coord m n k z - coord m n k w) * z.1 := by
  have ht := hz.two
  have hs := hw.two
  have hu : (0 : ℝ) < z.1 := by exact_mod_cast (by omega : 0 < z.1)
  have hv : (0 : ℝ) < w.1 := by exact_mod_cast (by omega : 0 < w.1)
  have hp : (0 : ℝ) < m + (k : ℝ) := by positivity
  unfold coord at hle ⊢
  rw [sub_le_sub_iff_right,div_le_div_iff₀ hv hu,mul_assoc,mul_assoc,
    mul_le_mul_iff_right₀ hp] at hle
  have hc : w.2 * z.1 ≤ z.2 * w.1 := by exact_mod_cast hle
  have hlt : w.2 * z.1 < z.2 * w.1 := by
    apply lt_of_le_of_ne hc
    intro he
    have he₁ : w.1 = z.1 := Nat.dvd_antisymm
      (hw.reduced.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left _ _))
      (hz.reduced.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _))
    rw [he₁] at he
    exact hne (Prod.ext he₁ (Nat.eq_of_mul_eq_mul_right (by omega) he))
  have hgap : (w.2 : ℝ)*z.1 + 1 ≤ (z.2 : ℝ)*w.1 := by exact_mod_cast hlt
  have hbound : (h : ℝ)*w.1 ≤ m + (k : ℝ) := by exact_mod_cast hw.bound
  field_simp
  nlinarith only [hbound,mul_le_mul_of_nonneg_left hgap hp.le]

theorem charge (hk : 0 < k) (hz : Valid m n k h z) (hw : Valid m n k h w)
    (hne : w ≠ z) (hle : coord m n k w ≤ coord m n k z) :
    (h : ℝ)^2 * cost k z ≤ (k * (h : ℝ) + (m + (k : ℝ))) *
      (coord m n k z - coord m n k w) := by
  have ht := hz.two
  have hu : (0 : ℝ) < z.1 := by exact_mod_cast (by omega : 0 < z.1)
  have hb : z.1 * cost k z ≤ k + z.1 := by
    unfold cost
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (k-1) z.1
    omega
  have hb' : (z.1 : ℝ) * cost k z ≤ k + (z.1 : ℝ) := by exact_mod_cast hb
  have hbound : (h : ℝ)*z.1 ≤ m + (k : ℝ) := by exact_mod_cast hz.bound
  have hc : (h : ℝ) * (z.1 * (cost k z : ℝ)) ≤ k * (h : ℝ) + (m + (k : ℝ)) := by
    nlinarith only [hbound,mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) h)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hle))
  have ha := space hk hz hw hne hle
  nlinarith only [mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ h * (cost k z : ℝ) by positivity)]

private theorem initial_cost (hk : 0 < k) (hs : ∀ z ∈ S, Valid m n k h z)
    {b : ℝ} (hb : 0 ≤ b) (hr : ∀ z ∈ S, coord m n k z ≤ b) :
    (h : ℝ)^2 * (∑ z ∈ S, (cost k z : ℝ)) ≤
      (h : ℝ)^2 * (k + 1) / 2 + (k * (h : ℝ) + (m + (k : ℝ))) * b := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨z,hz,hmax⟩ := exists_max_image S (coord m n k) hS
      rw [← sum_erase_add _ _ hz,mul_add]
      have hz' := hs z hz
      have hle := mul_le_mul_of_nonneg_left (hr z hz)
        (show (0:ℝ) ≤ k * (h : ℝ) + (m + (k : ℝ)) by positivity)
      by_cases he : (S.erase z).Nonempty
      · obtain ⟨w,hw,hwmax⟩ := exists_max_image (S.erase z) (coord m n k) he
        obtain ⟨hne,hw'⟩ := mem_erase.mp hw
        have ha := ih _ (erase_ssubset hz) (fun y hy ↦ hs y (mem_erase.mp hy).2)
          (located (hs w hw')).1 hwmax
        have hc := charge hk hz' (hs w hw') hne (hmax w hw')
        linarith only [ha,hc,hle]
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty,mul_zero,zero_add]
      have hh : 2 * cost k z ≤ k+1 := by
        have := (Nat.mul_le_mul_right ((k-1)/z.1) hz'.two).trans (Nat.mul_div_le _ _)
        unfold cost
        omega
      have hh' : 2 * (cost k z : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hh
      apply le_add_of_le_of_nonneg _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hh' (sq_nonneg (h : ℝ))]
    rw [not_nonempty_iff_eq_empty.mp hS,sum_empty,mul_zero]
    positivity

theorem total_cost (hk : 0 < k) (hs : ∀ z ∈ S, Valid m n k h z) :
    2 * h^2 * (∑ z ∈ S, cost k z) ≤ h^2 * (k+1) + 4*k*(k*h+(m+k)) := by
  have hp := initial_cost hk hs (by positivity : (0:ℝ) ≤ 2 * (k : ℝ))
    (fun z hz ↦ (located (hs z hz)).2)
  have ht : 2 * (h:ℝ)^2 * (∑ z ∈ S, (cost k z : ℝ)) ≤
      (h:ℝ)^2 * (k+1) + 4*k*(k*(h:ℝ)+(m+k)) := by linarith only [hp]
  exact_mod_cast ht

end Erdos677.Alignment.Sieve
