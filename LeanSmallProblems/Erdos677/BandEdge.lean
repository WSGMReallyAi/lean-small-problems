module

public import Mathlib

/-!
# 两个互素因子的同余消项、整块放大与参照倍数
-/

@[expose] public section
namespace Erdos677.BandEdge

variable {U V U' V' d c w z : ℤ} {C E : ℝ}

def edge (C E : ℝ) (U V d : ℤ) :=
  ∃ w : ℤ, V ∣ w ∧ U ∣ w - d ∧ |(w : ℝ) - C| ≤ E

/-- 用整数表示模一距离，把公共分母乘回两边。 -/
theorem eliminate (hc : U ∣ V * c - 1) :
    edge C E U V d ↔
      ∃ m : ℤ, |((V * (d * c + U * m) : ℤ) : ℝ) - C| ≤ E := by
  obtain ⟨b,hb⟩ := hc
  constructor
  · rintro ⟨w,⟨t,rfl⟩,⟨a,ha⟩,he⟩
    refine ⟨a * c - t * b,?_⟩
    have hv : d * c + U * (a * c - t * b) = t := by
      linear_combination t * hb - c * ha
    rwa [hv]
  rintro ⟨m,he⟩
  refine ⟨_,dvd_mul_right V _,⟨d * b + V * m,?_⟩,he⟩
  linear_combination d * hb

theorem weaken (hu : U ∣ U') (hv : V ∣ V') (h : edge C E U' V' d) :
    edge C E U V d := by
  obtain ⟨w,h₁,h₂,hw⟩ := h
  exact ⟨w,hv.trans h₁,hu.trans h₂,hw⟩

lemma near_unique (hv : 2 * E < (V : ℝ)) (hw : V ∣ w) (hz : V ∣ z)
    (h₁ : |(w : ℝ) - C| ≤ E) (h₂ : |(z : ℝ) - C| ≤ E) : w = z := by
  rw [abs_le] at h₁ h₂
  have he : |w - z| < V := by
    have ht : |(w : ℝ) - z| < (V : ℝ) := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact_mod_cast ht
  by_contra hn
  have ht := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn))
    (show V ∣ |w - z| by rw [dvd_abs]; exact dvd_sub hw hz)
  omega

theorem star (hv : 2 * E < (V : ℝ)) (hw : V ∣ w) (h₁ : |(w : ℝ) - C| ≤ E) :
    edge C E U V d ↔ U ∣ w - d := by
  constructor
  · rintro ⟨z,hz,hd,h₂⟩
    rwa [near_unique hv hw hz h₁ h₂]
  exact fun h => ⟨w,hw,h,h₁⟩

theorem agree (hw : V ∣ w) (h₁ : |(w : ℝ) - C| ≤ E)
    (hv : 2 * E < (V : ℝ)) (hu : U.natAbs.Coprime V.natAbs)
    (hz : edge C E U V 0) : U * V ∣ w := by
  have hd := (star hv hw h₁).mp hz
  rw [sub_zero] at hd
  exact Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_mul]
    exact hu.mul_dvd_of_dvd_of_dvd (Int.natAbs_dvd_natAbs.mpr hd)
      (Int.natAbs_dvd_natAbs.mpr hw))

end Erdos677.BandEdge
