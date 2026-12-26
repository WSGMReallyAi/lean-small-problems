module

public import LeanSmallProblems.Erdos677.DirectionSieve

/-!
# 方向块二项式的精确约除

长度 r 的区间与二项式相差 r! / loss(a,r)。当 r ≤ h 时，此因子也整除
低层最小公倍数 L_h。将它同时除掉后，就能读出二项式中还可约去的部分。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Period
open scoped Nat

variable {a r h m n k : ℕ}

def intervalCredit (a r h : ℕ) : ℕ := Nat.lcmUpto h * loss a r / r !

def credit (m n k h : ℕ) (z : ℕ × ℕ) : ℕ :=
  intervalCredit (low m n h z) (high m n k z - low m n h z) h

theorem loss_dvd_factorial (a r : ℕ) : loss a r ∣ r ! := by
  cases r with
  | zero => simp [loss]
  | succ r =>
    exact (loss_dvd (Nat.succ_pos r) a).trans (Nat.factorial_dvd_factorial (Nat.sub_le _ _))

theorem interval_factor (a r : ℕ) :
    lcmInterval a r = (r ! / loss a r) * (a + r).choose r := by
  apply Nat.eq_of_mul_eq_mul_left (loss_pos a r)
  rw [recover,prodI_eq_factorial_mul_choose,← mul_assoc,
    Nat.mul_div_cancel' (loss_dvd_factorial a r)]

theorem choose_dvd_interval (a r : ℕ) : (a + r).choose r ∣ lcmInterval a r := by
  rw [interval_factor]
  exact dvd_mul_left _ _

theorem interval_split (hr : r ≤ h) (a : ℕ) :
    Nat.lcmUpto h = (r ! / loss a r) * intervalCredit a r h := by
  have hd : r ! ∣ Nat.lcmUpto h * loss a r := by
    have he := recover 0 r
    rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,
      Nat.choose_self,mul_one] at he
    rw [← he,mul_comm (Nat.lcmUpto h)]
    exact Nat.mul_dvd_mul (minimal_loss a r) (Nat.lcmUpto_dvd_lcmUpto hr)
  apply Nat.eq_of_mul_eq_mul_left (loss_pos a r)
  rw [← mul_assoc,Nat.mul_div_cancel' (loss_dvd_factorial a r),intervalCredit,
    Nat.mul_div_cancel' hd,mul_comm]

theorem interval_credit_dvd (hr : r ≤ h) (a : ℕ) :
    intervalCredit a r h ∣ Nat.lcmUpto h :=
  ⟨r ! / loss a r,by rw [mul_comm]; exact interval_split hr a⟩

theorem interval_balance (hr : r ≤ h) (a : ℕ) :
    lcmInterval a r * intervalCredit a r h = Nat.lcmUpto h * (a + r).choose r := by
  rw [interval_factor,interval_split hr a,mul_right_comm]

/-- 节省量分成与起点无关的层级商和一个已有的周期系数。 -/
theorem interval_credit_eq (hr : r ≤ h) (a : ℕ) :
    intervalCredit a r h = (Nat.lcmUpto h / Nat.lcmUpto r) * coef a 0 r := by
  have hf := recover 0 r
  rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,
    Nat.choose_self,mul_one] at hf
  have hd : loss 0 r * coef a 0 r = loss a r := by
    rw [coef,Nat.gcd_eq_right (minimal_loss a r),Nat.mul_div_cancel' (minimal_loss a r)]
  have he : r ! * (Nat.lcmUpto h / Nat.lcmUpto r * coef a 0 r) =
      Nat.lcmUpto h * loss a r := by
    rw [← hf,← mul_assoc,mul_assoc (loss 0 r),Nat.mul_div_cancel' (Nat.lcmUpto_dvd_lcmUpto hr),
      mul_comm (loss 0 r),mul_assoc,hd]
  rw [intervalCredit,← he,Nat.mul_div_cancel_left _ (Nat.factorial_pos r)]

theorem width_mul_credit_dvd (hr : r ≤ h) (hr' : 0 < r) (a : ℕ) :
    r * intervalCredit a r h ∣ Nat.lcmUpto h := by
  have hd : r ∣ r ! / loss a r := by
    apply Nat.dvd_of_mul_dvd_mul_left (loss_pos a r)
    rw [Nat.mul_div_cancel' (loss_dvd_factorial a r),mul_comm,← Nat.mul_factorial_pred hr'.ne']
    exact Nat.mul_dvd_mul_left _ (loss_dvd hr' a)
  exact (Nat.mul_dvd_mul_right hd _).trans (interval_split hr a).symm.dvd

theorem coef_dvd_choose (a r : ℕ) : coef a 0 r ∣ (a + r).choose r := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.lcmUpto_pos r)
  rw [← interval_balance le_rfl a,interval_credit_eq le_rfl a,
    Nat.div_self (Nat.lcmUpto_pos r),one_mul]
  exact Nat.mul_dvd_mul_right (Signal.base_dvd a r) _

theorem coef_dvd_saving (hr : r ≤ h) (a : ℕ) :
    coef a 0 r ∣ ((a + r).choose r).gcd (intervalCredit a r h) := by
  rw [interval_credit_eq hr]
  exact Nat.dvd_gcd (coef_dvd_choose a r) (dvd_mul_left _ _)

theorem interval_ratio (hr : r ≤ h) (a : ℕ) :
    lcmInterval a r / (lcmInterval a r).gcd (Nat.lcmUpto h) =
      (a + r).choose r / ((a + r).choose r).gcd (intervalCredit a r h) := by
  have hp := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (loss_dvd_factorial a r))
    (loss_pos a r)
  rw [interval_factor,interval_split hr a,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hp]

private lemma factor_eq (m n k h : ℕ) (z : ℕ × ℕ) :
    factor m n k h z = (low m n h z + (high m n k z - low m n h z)).choose
      (high m n k z - low m n h z) := by
  unfold factor
  rcases le_total (low m n h z) (high m n k z) with hle|hle
  · rw [Nat.add_sub_of_le hle]
  · simp [Nat.sub_eq_zero_of_le hle]

theorem credit_dvd (hk : k ≤ h) (z : ℕ × ℕ) : credit m n k h z ∣ Nat.lcmUpto h :=
  interval_credit_dvd ((width m n k h z).trans hk) _

theorem credit_pos (hk : k ≤ h) (z : ℕ × ℕ) : 0 < credit m n k h z :=
  Nat.pos_of_dvd_of_pos (credit_dvd hk z) (Nat.lcmUpto_pos h)

theorem block_balance (hk : k ≤ h) (z : ℕ × ℕ) :
    block m n k h z * credit m n k h z = Nat.lcmUpto h * factor m n k h z := by
  rw [factor_eq]
  exact interval_balance ((width m n k h z).trans hk) _

theorem factor_dvd_block (m n k h : ℕ) (z : ℕ × ℕ) :
    factor m n k h z ∣ block m n k h z := by
  rw [factor_eq]
  exact choose_dvd_interval _ _

theorem block_ratio (hk : k ≤ h) (z : ℕ × ℕ) :
    block m n k h z / (block m n k h z).gcd (Nat.lcmUpto h) =
      factor m n k h z / (factor m n k h z).gcd (credit m n k h z) := by
  rw [factor_eq]
  exact interval_ratio ((width m n k h z).trans hk) _

end Erdos677.Alignment.Sieve
