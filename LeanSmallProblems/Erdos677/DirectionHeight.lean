module

public import LeanSmallProblems.Erdos677.Alignment

/-!
# 按高度排除整个有理方向族

把对齐项数同时用于行列式距离上界和阶乘节省。几何估计取自
Kapre 引理 4 的区间论证。无需该文的有限计算或素数间隔假设。
-/

@[expose] public section
namespace Erdos677.Alignment
open Finset Period Auxiliary
open scoped Nat

variable {m n k s t u a H : ℕ}

def rate (s t : ℕ) := s + t + if t = 1 then 1 else 0

def spans (m n k s t H : ℕ) :=
  t * (m+k) ≤ s * (n+1) + H ∧ s * (n+k) ≤ t * (m+1) + H

theorem outside (h : spans m n k s t H)
    (x : ℕ) (hx : x ∈ Ioc m (m + k)) (y : ℕ) (hy : y ∈ Ioc n (n + k))
    (hne : t * x ≠ s * y) : x.gcd y ∣ Nat.lcmUpto H := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  have hx' := Nat.mul_le_mul_left t (show m+1 ≤ x from hx₁)
  have hy' := Nat.mul_le_mul_left s (show n+1 ≤ y from hy₁)
  have hx'' := Nat.mul_le_mul_left t hx₂
  have hy'' := Nat.mul_le_mul_left s hy₂
  have dx : x.gcd y ∣ t*x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have dy : x.gcd y ∣ s*y := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  rw [← lcmInterval_zero_eq_lcmUpto]
  apply dvd_lcmInterval (Nat.gcd_pos_of_pos_left _ (by omega))
  rcases lt_or_gt_of_ne hne with he|he
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt he) (Nat.dvd_sub dy dx)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt he) (Nat.dvd_sub dx dy)
  omega

private lemma shrink {b : ℕ} (ht : 0 < t) (hst : t < s) (ha : b ≤ k - (b + 1)) :
    (s+t)*(k-1) ≤ rate s t * (k-(b+1)) + s*t*b := by
  have he : k-1 = (k-(b+1)) + b := by omega
  rw [he,mul_add]
  unfold rate
  split
  · rename_i ht'
    subst t
    nlinarith
  · have hu : s+t ≤ s*t := by
      have h₁ := Nat.mul_le_mul_left s (by omega : 2 ≤ t)
      have h₂ := Nat.mul_le_mul_left t (by omega : 2 ≤ s)
      rw [mul_comm t s] at h₂
      omega
    rw [add_zero]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _

theorem geometry (hk : 2 ≤ k) (ht : 0 < t) (hst : t < s)
    (ha : a = count m n k s t) (hi : inside m n k s t) :
    a < k ∧ a ≤ rate s t * (k - a) ∧ spans m n k s t (rate s t * (k - a)) := by
  have hs : 2 ≤ s := by omega
  have hr : 2 ≤ rate s t := by unfold rate; omega
  obtain ⟨hi₁,hi₂⟩ := hi
  have left : t*(m+k) + s*(n+k) = t*(m+1) + s*(n+1) + (s+t)*(k-1) := by
    have he : k = k-1+1 := by omega
    conv_lhs => rw [he]
    ring
  cases a with
  | zero =>
    have hle : (s+t)*(k-1) ≤ rate s t * (k-0) :=
      Nat.mul_le_mul (by unfold rate; omega) (by omega)
    unfold spans
    omega
  | succ b =>
    let u := start m n s t
    have mem := fun z hz ↦ (hit (by omega : 0 < s) ht (show u = start m n s t from rfl)
      ha (z := z)).mp hz
    obtain ⟨h₁,h₂⟩ := mem (u+1) (mem_Ioc.mpr (by omega))
    obtain ⟨h₃,h₄⟩ := mem (u+(b+1)) (mem_Ioc.mpr (by omega))
    simp only [mem_Ioc] at h₁ h₂ h₃ h₄
    have hb : b ≤ k-(b+1) := by
      have hu := Nat.mul_le_mul_right b hs
      have hv : s*(u+1)+s*b = s*(u+(b+1)) := by ring
      omega
    have hk' : b+1 < k := by omega
    have h₅ : s*(n+1) + s*t*b ≤ t*(m+k) := by
      linarith only [Nat.mul_le_mul_left s (show n+1 ≤ t*(u+1) from h₂.1),
        Nat.mul_le_mul_left t h₃.2]
    have h₆ : t*(m+1) + s*t*b ≤ s*(n+k) := by
      linarith only [Nat.mul_le_mul_left t (show m+1 ≤ s*(u+1) from h₁.1),
        Nat.mul_le_mul_left s h₄.2]
    have h₇ := shrink ht hst hb
    have h₈ := Nat.mul_le_mul_right (k-(b+1)) hr
    unfold spans
    omega

/-- 实际宽度 H 可以单独取得，比使用整个相交区间更灵活。 -/
theorem power {E : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hs : 0 < s) (hc : s.Coprime t)
    (ha : a = count m n k s t) (hl : a < k) (haH : a ≤ H)
    (h : spans m n k s t H) (he' : 0 < E) (hd : shared m n k (Nat.lcmUpto H * E)) :
    coef n m k * ((m+1)^(k-a) * s^a) ≤ (k-1)^(k-a-1) * (4^H * E) := by
  have he := bound (by omega : 0 < k) (by omega : 0 < s) ht hc rfl ha hd
    ((Nat.lcmUpto_dvd_lcmUpto haH).trans (dvd_mul_right _ _))
    (Nat.mul_pos (Nat.lcmUpto_pos _) he')
    (fun x hx y hy hne ↦ dvd_mul_of_dvd_left (outside h x hx y hy hne) _)
  have hf : (k-1)! ≤ (k-1)^(k-a-1) * a ! := by
    have hh := Nat.factorial_mul_ascFactorial a (k-a-1)
    have hu := Nat.ascFactorial_le_pow_add a (k-a-1)
    rw [show a+(k-a-1) = k-1 by omega] at hh hu
    rw [← hh,mul_comm _ (a !)]
    exact Nat.mul_le_mul_left _ hu
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos a)
  apply he.trans
  rw [mul_right_comm _ (4^H * E)]
  exact Nat.mul_le_mul hf (Nat.mul_le_mul_right _ (lcmUpto_le_four_pow H))

/-- 一条不依赖外部计算的全长度界。 -/
theorem direction (hk : 2 ≤ k) (ht : 0 < t) (hst : t < s) (hc : s.Coprime t)
    (hi : inside m n k s t) (hd : lcmInterval m k ∣ lcmInterval n k) :
    m + 1 ≤ (k - 1) * 4 ^ rate s t := by
  let a := count m n k s t
  obtain ⟨hl,haH,h⟩ := geometry (a := a) hk ht hst rfl hi
  have hb := power hk ht (by omega : 0 < s) hc rfl hl haH h (by decide : 0 < 1)
    (shared_of_dvd _ hd)
  rw [mul_one] at hb
  have hp : 0 < k-a := by omega
  apply (Nat.pow_le_pow_iff_left hp.ne').mp
  rw [mul_pow,← pow_mul]
  have hu := Nat.le_mul_of_pos_right ((m+1)^(k-a)) (pow_pos (by omega : 0 < s) a)
  have hv := Nat.le_mul_of_pos_left ((m+1)^(k-a)*s^a) (coef_pos n m k)
  exact ((hu.trans hv).trans hb).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)))

/-- 用周期对预测的方向，直接证明行列式非零。 -/
theorem nonzero {C D : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hp : prodI m k * C = prodI n k * D) (hcd : C.Coprime D)
    (ht : 0 < t) (hst : t < s) (hc : s.Coprime t)
    (hn : near m k (coef n m k) (coef m n k) s t)
    (hh : (k - 1) * 4 ^ rate s t ≤ m) : 0 < delta m n k C D := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,zero_iff hp hcd]
  exact avoid (by omega) hm hn (fun he hi ↦
    (Nat.lt_succ_of_le hh).not_ge (direction hk ht hst hc hi he.dvd))

end Erdos677.Alignment
