module

public import LeanSmallProblems.Erdos677.CutShift

/-!
# 两个正有理数乘法相关时的对数间隙

只在周期比值有正赋值的一个素数处读取指数。任意整数次幂均可使用。
-/

@[expose] public section
namespace Erdos677.CutDependence
open Real

variable {R T : ℚ} {p k a b : ℕ} {t x y : ℤ}

theorem proportional (hp : p.Prime) (hx : x ≠ 0) (he : R ^ x = T ^ y) :
    (padicValRat p T : ℝ) * log (R : ℝ) = (padicValRat p R : ℝ) * log (T : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv := congrArg (padicValRat p) he
  rw [padicValRat.zpow, padicValRat.zpow] at hv
  have hv' : (x : ℝ) * padicValRat p R = y * (padicValRat p T : ℝ) := by exact_mod_cast hv
  have hl := congrArg (fun z : ℚ ↦ log (z : ℝ)) he
  simp only [Rat.cast_zpow, log_zpow] at hl
  apply mul_left_cancel₀ (by exact_mod_cast hx : (x : ℝ) ≠ 0)
  rw [mul_left_comm, hl, ← mul_assoc (x : ℝ), hv']
  ring

theorem gap (hp : p.Prime) (hv : 0 < padicValRat p T) (ht : 1 < T)
    (he : R ^ x = T ^ y) (h : (k : ℝ) * log (R : ℝ) - t * log (T : ℝ) ≠ 0)
    (hl : (padicValRat p T : ℝ) * |(k : ℝ) * log (R : ℝ) - t * log (T : ℝ)| < log (T : ℝ)) :
    x = 0 ∧ y = 0 := by
  have hh := Real.log_pos (show 1 < (T : ℝ) by exact_mod_cast ht)
  by_cases hx : x = 0
  · subst x
    have hw := congrArg (fun z : ℚ ↦ log (z : ℝ)) he
    simp only [zpow_zero, Rat.cast_one, log_one, Rat.cast_zpow, log_zpow] at hw
    exact ⟨rfl, by exact_mod_cast (mul_eq_zero.mp hw.symm).resolve_right hh.ne'⟩
  have heq := proportional hp hx he
  let D := (k : ℤ) * padicValRat p R - t * padicValRat p T
  have he' : (padicValRat p T : ℝ) * (k * log (R : ℝ) - t * log (T : ℝ)) =
      D * log (T : ℝ) := by
    unfold D
    push_cast
    rw [mul_sub, mul_left_comm _ (k : ℝ), heq]
    ring
  have hv' : 0 < (padicValRat p T : ℝ) := by exact_mod_cast hv
  have hD : D ≠ 0 := by
    intro hd
    rw [hd, Int.cast_zero, zero_mul] at he'
    exact (mul_ne_zero hv'.ne' h) he'
  have hw := congrArg abs he'
  rw [abs_mul, abs_mul, abs_of_pos hv', abs_of_pos hh] at hw
  rw [hw] at hl
  exact False.elim (hl.not_ge (le_mul_of_one_le_left hh.le (by exact_mod_cast Int.one_le_abs hD)))

theorem lower (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k) :
    1 / (Nat.lcmUpto k : ℝ) ≤ log (((b : ℚ) / a : ℚ) : ℝ) := by
  have hb' := ha.trans hb
  have hpa : 0 < (a : ℝ) := by positivity
  have hpb : 0 < (b : ℝ) := by positivity
  have hx : (a : ℝ) + 1 ≤ b := by exact_mod_cast hb
  have hh := log_le_sub_one_of_pos (div_pos hpa hpb)
  rw [log_div hpa.ne' hpb.ne'] at hh
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, log_div hpb.ne' hpa.ne']
  calc
    _ ≤ 1 / (b : ℝ) := one_div_le_one_div_of_le hpb
      (by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) hd)
    _ ≤ 1 - (a : ℝ) / b := by rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hpb]; linarith
    _ ≤ _ := by linarith

theorem period (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k)
    (heq : T = (b : ℚ) / a)
    (he : R ^ x = T ^ y) (h : (k : ℝ) * log (R : ℝ) - t * log (T : ℝ) ≠ 0)
    (hl : (Nat.log 2 k : ℝ) * |(k : ℝ) * log (R : ℝ) - t * log (T : ℝ)| <
      1 / (Nat.lcmUpto k : ℝ)) : x = 0 ∧ y = 0 := by
  subst T
  obtain ⟨p,hp,hv,hb'⟩ := PeakSlope.witness ha hb hd
  have : Fact p.Prime := ⟨hp⟩
  have hb₀ := ha.trans hb
  have hw : padicValRat p ((b : ℚ) / a) = (b.factorization p : ℤ) - a.factorization p := by
    rw [padicValRat.div (by positivity) (by positivity), padicValRat.of_nat, padicValRat.of_nat,
      ← Nat.factorization_def b hp, ← Nat.factorization_def a hp]
  have ht : 1 < (b : ℚ) / a := (one_lt_div (by positivity)).mpr (by exact_mod_cast hb)
  apply gap hp (by rw [hw]; omega) ht he h
  exact (mul_le_mul_of_nonneg_right
    (show (padicValRat p ((b : ℚ) / a) : ℝ) ≤ Nat.log 2 k by
      exact_mod_cast (show padicValRat p ((b : ℚ) / a) ≤ (Nat.log 2 k : ℤ) by omega))
    (abs_nonneg _)).trans_lt (hl.trans_le (lower ha hb hd))

end Erdos677.CutDependence
