module

public import LeanSmallProblems.Erdos677.TernaryCover
public import LeanSmallProblems.Erdos677.RelayLift

/-!
# 同一早段、同一标号下能任意选择的晚段剩余类

写 M_x = WT，W 与 T 互素且 W 整除 k。平移 T 同时保持覆盖与损耗。
另可保留与指定素数互素的任意位置信息。没有上限或首次性要求。
-/

@[expose] public section
namespace Erdos677.ReturnFree
open Finset PascalPeak TernaryStep
open scoped Nat

variable {k x y z W T Q p h : ℕ}

lemma keep (hk : 0 < k) (he : lcmInterval x k = W * T) (hw : W ∣ k)
    (hc : W.Coprime T) (hd : lcmInterval x k ∣ lcmInterval y k)
    (hy : y < z) (hz : z ≡ y [MOD T]) :
    lcmInterval x k ∣ lcmInterval z k ∧ top z (k - 1) = top y (k - 1) := by
  have hT : 0 < T := Nat.pos_of_mul_pos_left (he ▸ lcmInterval_pos x k : 0 < W * T)
  have h₁ : W ∣ lcmInterval z k := hw.trans ((Cross.upto hk le_rfl).trans (Signal.base_dvd z k))
  have h₂ : T ∣ lcmInterval y k := (dvd_mul_left _ _).trans (he.symm.dvd.trans hd)
  have h₃ : T ∣ lcmInterval z k := by
    have hj := ReturnClass.project hk hT hz
    rw [Nat.gcd_eq_right h₂] at hj
    exact Nat.gcd_eq_right_iff_dvd.mp hj
  refine ⟨he.dvd.trans (hc.mul_dvd_of_dvd_of_dvd h₁ h₃), ?_⟩
  have hm : T ∣ z - y := (Nat.modEq_iff_dvd' hy.le).mp hz.symm
  have hv : Nat.lcmUpto k ∣ k.lcm (z - y) :=
    (Signal.base_dvd x k).trans (he.dvd.trans (hc.mul_dvd_of_dvd_of_dvd
      (hw.trans (Nat.dvd_lcm_left _ _)) (hm.trans (Nat.dvd_lcm_right _ _))))
  have hl := (Period.exact_period hk (Nat.sub_pos_of_lt hy)).mpr hv y
  rw [Nat.add_sub_of_le hy.le] at hl
  rw [top, top, Nat.sub_add_cancel hk, hl]

theorem class_lift (hk : 0 < k) (he : lcmInterval x k = W * T) (hw : W ∣ k)
    (hc : W.Coprime T) (hd : lcmInterval x k ∣ lcmInterval y k)
    (hQ : 0 < Q) (hcop : Q.Coprime T) (a H : ℕ) :
    ∃ z, H ≤ z ∧ y < z ∧ z ≡ y [MOD T] ∧ z ≡ a [MOD Q] ∧
      lcmInterval x k ∣ lcmInterval z k ∧ top z (k - 1) = top y (k - 1) := by
  obtain ⟨t, ht, hv⟩ := Nat.chineseRemainder hcop a y
  let s := (H + y + 1) * (Q * T)
  have hT : 0 < T := Nat.pos_of_mul_pos_left (he ▸ lcmInterval_pos x k : 0 < W * T)
  have hl : H + y + 1 ≤ s := Nat.le_mul_of_pos_right _ (by positivity)
  have hy : y < t + s := by omega
  have hm : t + s ≡ y [MOD T] := by
    have h : T ∣ s := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact (by simpa using h.modEq_zero_nat.add_left t : t + s ≡ t [MOD T]).trans hv
  refine ⟨t + s, by omega, hy, hm, ?_, keep hk he hw hc hd hy hm⟩
  have h : Q ∣ s := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact (by simpa using h.modEq_zero_nat.add_left t : t + s ≡ t [MOD Q]).trans ht

lemma bin_mod (hp : p.Prime) (n : ℕ) (k : ℕ)
    (hz : z ≡ y [MOD p ^ ((k !).factorization p + n)]) :
    bin k z ≡ bin k y [MOD p ^ n] := by
  have hh := ShiftShadow.translate hz k
  rw [prodI_eq_factorial_mul_choose, prodI_eq_factorial_mul_choose, pow_add,
    ← Nat.ordProj_mul_ordCompl_eq_self (k !) p] at hh
  have hc := Nat.coprime_ordCompl hp (Nat.factorial_pos k).ne'
  rw [mul_assoc, mul_assoc, Nat.ordProj_mul_ordCompl_eq_self] at hh
  exact Nat.ModEq.cancel_left_of_coprime (hc.pow_left n).gcd_eq_one
    (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) hh)

theorem image (hk : 0 < k) (he : lcmInterval x k = W * T) (hw : W ∣ k)
    (hc : W.Coprime T) (hh : h ∣ budget (k - 1))
    (hp : p.Prime) (hcop : p.Coprime T) (n a H : ℕ) :
    ∃ z, H ≤ z ∧ ReturnFirst.cover x k z ∧ top z (k - 1) = h ∧
      bin k z ≡ bin k a [MOD p ^ n] := by
  obtain ⟨y, hy, hd, hl⟩ := (ReturnLabel.covers (r := k - 1)
    (lcmInterval_pos x k) (x + k)).mpr hh
  rw [Nat.sub_add_cancel hk] at hd
  obtain ⟨z, hz, hyz, _, ha, hv, ht⟩ := class_lift hk he hw hc hd
    (pow_pos hp.pos ((k !).factorization p + n)) (hcop.pow_left _) a H
  exact ⟨z, hz, ⟨by omega, hv⟩, ht.trans hl, bin_mod hp n k ha⟩

end Erdos677.ReturnFree
