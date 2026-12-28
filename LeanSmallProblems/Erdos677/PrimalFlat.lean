module

public import LeanSmallProblems.Erdos677.PrimalPlane

/-! # 共同矩阵行列式为零时的整数间隔 -/

@[expose] public section
namespace Erdos677.PrimalFlat
open PrimalTrace PrimalPlane

theorem reverse {p q x y : ℤ} (h : p * y - q * x ≠ 0)
    (hs : |p * y - q * x| < x + y) : p * x - q * y ≠ 0 := by
  intro hh
  have he : p * y - q * x = (p - q) * (x + y) := by linear_combination -hh
  rw [he,abs_mul] at hs
  rw [he] at h
  have hp := Int.one_le_abs (left_ne_zero_of_mul h)
  exact hs.not_ge ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hp))

variable {p q x y t T K Z z : ℝ}

theorem distance {b r : ℝ} (hT : 0 < T) (hy : |y| ≤ 2 * T) (h : 1 ≤ |b|)
    (he : y * r = b - z) (hz : T * |z| ≤ 2 * K * Z) (hs : 16 * K * Z < T) :
    1 ≤ 4 * T * |r| := by
  have h₀ : |z| ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ hT
    linarith only [hz,hs,hT]
  have ht := abs_add_le (y * r) z
  rw [he,sub_add_cancel,← he,abs_mul] at ht
  linarith only [h₀,ht,h,mul_le_mul_of_nonneg_right hy (abs_nonneg r)]

theorem length (hT : 0 < T) (hK : 0 ≤ K) (hy : |y| ≤ 2 * T)
    (hz : 1 ≤ |z|) (hp : |p| ≤ Z) (hq : |q| ≤ Z)
    (h₁ : 1 ≤ |p * y - q * x|) (h₂ : 1 ≤ |p * x - q * y|)
    (hδ : T * |t * y - x| ≤ 2 * K)
    (hw : T ^ 3 * |defect (z * p ^ 2) (z * p * q) (z * q ^ 2) t| ≤ K * Z) :
    T ≤ 16 * K * Z := by
  by_contra! hs
  have hu : 1 ≤ 4 * T * |p - t * q| := by
    apply distance (z := (t * y - x) * q) hT hy h₁ (by ring) _ hs
    rw [abs_mul,← mul_assoc]
    exact mul_le_mul hδ hq (abs_nonneg _) (by positivity)
  have hv : 1 ≤ 4 * T * |t * p - q| := by
    apply distance (z := -((t * y - x) * p)) hT hy h₂ (by ring) _ hs
    rw [abs_neg,abs_mul,← mul_assoc]
    exact mul_le_mul hδ hp (abs_nonneg _) (by positivity)
  rw [factor,abs_mul,abs_mul] at hw
  have hl := mul_le_mul hu hv zero_le_one (by positivity)
  have hh := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity :
    0 ≤ |p - t * q| * |t * p - q|) hz) (by positivity : 0 ≤ T ^ 3)
  linarith only [hw,hh,mul_le_mul_of_nonneg_left hl hT.le,hs]

theorem parametrization {u j h : ℤ} (hr : det u j h = 0) :
    ∃ z p q : ℤ, u = z * p ^ 2 ∧ j = z * p * q ∧ h = z * q ^ 2 := by
  unfold det at hr
  by_cases hz : j = 0
  · subst j
    have ht : u = 0 ∨ h = 0 := by simpa using hr
    rcases ht with hu|hh
    · exact ⟨h,0,1,by simp [hu]⟩
    · exact ⟨u,1,0,by simp [hh]⟩
  have hg := Int.gcd_pos_of_ne_zero_right u hz
  let g : ℤ := Int.gcd u j
  let p := u / g
  let q := j / g
  have hp : g * p = u := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hq : g * q = j := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hnp : p ≠ 0 := by
    intro he
    rw [he,mul_zero] at hp
    simp [← hp,hz] at hr
  have hnq : q ≠ 0 := by intro he; rw [he,mul_zero] at hq; exact hz hq.symm
  have hc : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
  obtain ⟨z,he⟩ := kernel (u := u) (j := j) (h := h) (g := g)
    (by unfold g; positivity) hnp hnq hc (by rw [hp,hq,mul_comm]) (by
      rw [hp,hq]; linear_combination -hr)
  exact ⟨z,p,q,he⟩

end Erdos677.PrimalFlat
