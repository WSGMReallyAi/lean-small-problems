module

public import LeanSmallProblems.Erdos677.RayDigitGap
public import LeanSmallProblems.Erdos677.RayProfile
public import LeanSmallProblems.Erdos677.Signal

/-!
# 从局部检验找出实际分歧的素数幂

先确定所有整除约化尺度的素数在两侧的指数差。
若这些素数的指数都相同，余数检验失败会强迫在该集合之外出现分歧。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Alignment.Sieve Auxiliary

variable {m n k p q g l e j D : ℕ}

/-- 模数只需支撑在约化尺度上，允许任意高的幂次。 -/
theorem support_dvd (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : D ∣ reducedScale g k ^ j) :
    D ∣ gap m n k ↔ D ∣ primitiveWeight k (coef n m k) (coef m n k) p q := by
  let F := primitiveWeight k (coef n m k) (coef m n k) p q
  let G := primitiveWeight k (coef m n k) (coef n m k) q p
  have hp := Nat.pos_of_mul_pos_right (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hf : F.Coprime G := by
    have h₁ : 0 < rayWeight k (coef n m k) p :=
      Nat.mul_pos (coef_pos _ _ _) (pow_pos hp _)
    unfold F G primitiveWeight
    rw [Nat.gcd_comm (rayWeight k (coef m n k) q)]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₁)
  have hv (r : ℕ) : IsCoprime (D : ℤ) (centeredProduct k g r) := by
    apply IsCoprime.of_isCoprime_of_dvd_left ((centered_coprime k g r).pow_left (m := j))
    have h := hd.trans (pow_dvd_pow_of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)) j)
    exact_mod_cast h
  have hr : D ∣ F * gap n m k ↔ D ∣ G * gap m n k := by
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]
    constructor
    · intro h
      apply (hv q).dvd_of_dvd_mul_left
      rw [← gap_primitive hx hy]
      exact h.mul_left _
    · intro h
      apply (hv p).dvd_of_dvd_mul_left
      rw [gap_primitive hx hy]
      exact h.mul_left _
  constructor
  · intro ht
    exact (Nat.Coprime.of_dvd_left ht (gap_coprime m n k)).dvd_of_dvd_mul_right
      (hr.mpr (ht.mul_left G))
  · intro ht
    exact (Nat.Coprime.of_dvd_left ht hf).dvd_of_dvd_mul_left (hr.mp (ht.mul_right _))

theorem gap_factorization (m n k l : ℕ) :
    (gap m n k).factorization l =
    (lcmInterval m k).factorization l - (lcmInterval n k).factorization l := by
  unfold Alignment.Sieve.gap common
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (lcmInterval_pos _ _).ne' (lcmInterval_pos _ _).ne', Finsupp.inf_apply]
  omega

/-- 对每个整除 w 的素数，直接读出一侧多出的指数。交换两段得到另一侧。 -/
theorem support_exact (hx : center m k = p * g) (hy : center n k = q * g)
    (hl : l.Prime) (hd : l ∣ reducedScale g k) :
    (lcmInterval m k).factorization l - (lcmInterval n k).factorization l =
    (primitiveWeight k (coef n m k) (coef m n k) p q).factorization l := by
  rw [← gap_factorization]
  have hp := Nat.pos_of_mul_pos_right (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hf : 0 < rayWeight k (coef n m k) p :=
    Nat.mul_pos (coef_pos _ _ _) (pow_pos hp _)
  have ht : 0 < primitiveWeight k (coef n m k) (coef m n k) p q :=
    Nat.div_pos (Nat.gcd_le_left _ hf) (Nat.gcd_pos_of_pos_left _ hf)
  have hh (e : ℕ) := support_dvd hx hy (pow_dvd_pow_of_dvd hd e)
  simp only [hl.pow_dvd_iff_le_factorization (gap_pos m n k).ne',
    hl.pow_dvd_iff_le_factorization ht.ne'] at hh
  exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)

def mismatch (m n k l : ℕ) : Prop :=
  ∃ e : ℕ, k < l ^ e ∧ l ^ e ∣ lcmInterval m k ∧ ¬ l ^ e ∣ lcmInterval n k

theorem mismatch_iff (hl : l.Prime) :
    mismatch m n k l ↔ l ∣ gap m n k := by
  have ht := hl.pow_dvd_iff_le_factorization (k := 1) (gap_pos m n k).ne'
  rw [pow_one, gap_factorization] at ht
  rw [ht]
  constructor
  · rintro ⟨e, _, ha, hb⟩
    rw [hl.pow_dvd_iff_le_factorization (lcmInterval_pos m k).ne'] at ha
    rw [hl.pow_dvd_iff_le_factorization (lcmInterval_pos n k).ne'] at hb
    omega
  · intro h
    let e := (lcmInterval n k).factorization l + 1
    have h₁ : l ^ e ∣ lcmInterval m k :=
      (hl.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne').mpr (by unfold e; omega)
    have h₂ : ¬ l ^ e ∣ lcmInterval n k := by
      rw [hl.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne']
      unfold e
      omega
    refine ⟨e, ?_, h₁, h₂⟩
    by_contra! hs
    exact h₂ ((Cross.upto (pow_pos hl.pos e) hs).trans (Signal.base_dvd n k))

theorem mismatch_support (hx : center m k = p * g) (hy : center n k = q * g)
    (hl : l.Prime) (hd : l ∣ reducedScale g k) :
    mismatch m n k l ↔ l ∣ primitiveWeight k (coef n m k) (coef m n k) p q :=
  (mismatch_iff hl).trans (support_dvd hx hy (j := 1) (by simpa using hd))

/-- 若所有支撑素数都通过检验，余数失败会迫使另一个素数出现实际分歧。 -/
theorem mismatch_outside (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : q ≤ p) (hd : admissiblePower k g p q D)
    (hc : (reducedScale g k).Coprime
      (primitiveWeight k (coef n m k) (coef m n k) p q *
        primitiveWeight k (coef m n k) (coef n m k) q p))
    (hf : ¬ digitTest k (coef n m k) (coef m n k) p q g D) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ reducedScale g k ∧ (mismatch m n k l ∨ mismatch n m k l) := by
  have hh : gap m n k * gap n m k ≠ 1 := by
    intro he
    have ha := Nat.eq_one_of_dvd_one (show gap m n k ∣ 1 by rw [← he]; exact dvd_mul_right _ _)
    have hb := Nat.eq_one_of_dvd_one (show gap n m k ∣ 1 by rw [← he]; exact dvd_mul_left _ _)
    apply hf
    rw [digitTest_iff hx hy hp hd, ha, hb]
  obtain ⟨l,hl,hl'⟩ := Nat.exists_prime_and_dvd hh
  have hu := hl.dvd_mul.mp hl'
  refine ⟨l, hl, ?_, by rwa [mismatch_iff hl, mismatch_iff hl]⟩
  intro h
  have hv : l ∣ primitiveWeight k (coef n m k) (coef m n k) p q *
      primitiveWeight k (coef m n k) (coef n m k) q p := by
    rcases hu with h₁ | h₁
    · exact ((support_dvd hx hy (j := 1) (by simpa using h)).mp h₁).mul_right _
    · exact ((support_dvd hy hx (j := 1) (by simpa using h)).mp h₁).mul_left _
  exact hl.not_dvd_one ((Nat.dvd_gcd h hv).trans hc.gcd_eq_one.dvd)

end Erdos677.Ray
