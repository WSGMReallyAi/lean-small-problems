module

public import LeanSmallProblems.Erdos677.QuotientNorm

/-!
# 平方根两侧评价与整数范数
-/

@[expose] public section
namespace Erdos677.QuotientReal
open QuotientNorm

noncomputable section

def h (a b : ℝ) (k : ℕ) (t : ℝ) := a*(t+b)^k - b*(t+a)^k

theorem trace {u v : ℤ} {r s : ℝ} (hu : r + s = 2 * u) (hv : r * s = v) (k : ℕ) :
    (tr u v k : ℝ) = r^k + s^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tr]; ring
  | one => simp [tr,hu]
  | more k ih ih' =>
    rw [tr]
    push_cast
    rw [← hu,← hv,ih',ih,pow_succ r (k+1),pow_succ s (k+1),pow_succ,pow_succ]
    ring

theorem formula {a b x z : ℤ} {t : ℝ} (ht : t ^ 2 * z = x) (k : ℕ) :
    (norm a b x z k : ℝ) = (z : ℝ)^k * h a b k t * h a b k (-t) := by
  have hb (c : ℤ) : (base c x z : ℝ) = z * (t+c) * (-t+c) := by
    unfold base
    push_cast
    rw [← ht]
    ring
  let r := (z : ℝ) * (t+b) * (-t+a)
  let s := (z : ℝ) * (t+a) * (-t+b)
  have hu : r+s = 2*((a*b*z-x : ℤ) : ℝ) := by
    unfold r s
    push_cast
    rw [← ht]
    ring
  have hv : r*s = ((base a x z * base b x z : ℤ) : ℝ) := by
    unfold r s
    rw [Int.cast_mul,hb,hb]
    ring
  unfold QuotientNorm.norm h
  push_cast
  rw [trace hu hv,hb,hb]
  unfold r s
  simp only [mul_pow]
  ring

theorem lower {A B k X Z : ℕ} {t : ℝ} (hk : 2 ≤ k) (ha : 0 < A) (hab : A < B)
    (hh : A.Coprime B) (ht : k * B ∣ Nat.lcmUpto k) (hx : X.Coprime Z)
    (hz : t ^ 2 * (Z : ℝ) = X) :
    1 ≤ (Z : ℝ)^k * |h A B k t| * |h A B k (-t)| := by
  have hp := Int.natAbs_pos.mpr (rational hk ha hab hh ht hx)
  have hu : 1 ≤ |(norm A B X Z k : ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (Nat.succ_le_of_lt hp)
  rw [formula (t := t) (by exact_mod_cast hz),abs_mul,abs_mul,abs_of_nonneg
    (show (0 : ℝ) ≤ ((Z : ℤ) : ℝ)^k by positivity)] at hu
  simpa using hu

end
end Erdos677.QuotientReal
