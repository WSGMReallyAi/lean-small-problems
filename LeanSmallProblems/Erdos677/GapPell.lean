module

public import LeanSmallProblems.Erdos677.MirrorRatio

/-!
# 同步改变等差数列的两项与整表平方因子

Pell 解先平方，使两个乘子均保持指定同余。对相邻两项作同一平移，
并把两个乘子记入间距。其余各项保留原有平方整除。
-/

@[expose] public section
namespace Erdos677.GapPell
open Finset

variable {k z d N b c H i a : ℕ} {q : ℕ → ℕ}

lemma nonsquare (hk : 0 < k) (ha : k ^ 2 < 4 * a) : ¬ IsSquare (a * (a + k)) := by
  rintro ⟨s,hs⟩
  have h₁ : 2 * s < 2 * a + k := by
    by_contra! h
    nlinarith only [hs, Nat.pow_le_pow_left h 2, Nat.mul_pos hk hk]
  have h₂ := Nat.pow_le_pow_left (show 2*s+1 ≤ 2*a+k by omega) 2
  have h₃ : a ≤ s := by
    by_contra! h
    nlinarith only [hs, Nat.pow_le_pow_left h.le 2, Nat.mul_pos (by omega : 0 < a) hk]
  nlinarith only [ha,h₂,hs,h₃]

lemma move (hk : 0 < k) (ha : k ^ 2 < 4 * a) (hN : 0 < N) (H : ℕ) :
    ∃ u v w : ℕ, H + 1 < v ∧ v < u ∧ u ≡ 1 [MOD N] ∧ v ≡ 1 [MOD N] ∧
      N ∣ w ∧ w + a = a*u^2 ∧ w + (a+k) = (a+k)*v^2 := by
  have hp : 0 < a := by omega
  obtain ⟨r,t,hr,ht,htN,he⟩ := MirrorRatio.pell (show 0 < a*(a+k) by positivity)
    (nonsquare hk ha) (show 0 < N*(H+2) by positivity)
  let R := 1+2*(a*(a+k)*t^2)
  let T := 2*r*t
  have hR : R^2 = 1 + a*(a+k)*T^2 := by
    unfold T R
    rw [mul_pow, mul_pow, he]
    ring
  have hT : H + 1 < T :=
    calc
      _ < H+2 := by omega
      _ ≤ t := Nat.le_of_dvd ht ((dvd_mul_left _ _).trans htN)
      _ ≤ T := Nat.le_mul_of_pos_left _ (by positivity)
  have hdiv : N ∣ t := (dvd_mul_right _ _).trans htN
  have hmod (x : ℕ) : R + x*T ≡ 1 [MOD N] := by
    have h₁ := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow hdiv (by decide : 2 ≠ 0)) (a*(a+k))) 2)
    have h₂ := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right hdiv (2*r)) x)
    simpa [R,T] using ((h₁.add_left 1).add h₂)
  let u := R + (a+k)*T
  let v := R + a*T
  have hv : H+1 < v := hT.trans_le ((Nat.le_mul_of_pos_left T hp).trans (Nat.le_add_left _ _))
  have hu : v < u := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_add_of_pos_right hk) (by omega : 0 < T)) _
  have hle : a ≤ a*u^2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hw := Nat.sub_add_cancel hle
  refine ⟨u,v,a*u^2-a,hv,hu,hmod _,hmod _,?_,hw,?_⟩
  · have hm : a*u^2 ≡ a [MOD N] := by simpa [u] using ((hmod (a+k)).pow 2).mul_left a
    exact (Nat.modEq_iff_dvd' hle).mp hm.symm
  rw [← add_assoc,hw]
  unfold u v
  simp only [add_sq, hR]
  ring

end Erdos677.GapPell
