module

public import LeanSmallProblems.Erdos677.State

/-!
# Erdős 677 从格子恢复公共系数

把每格约成互素的有符号整数对。每一步正反余项与任意格集乘积的公因数
都等于各格相应公因数的乘积。足够大的格集至多允许一对约分系数。
-/

@[expose] public section
namespace Erdos677.Readout
open Finset Packets Overlap Lift Recurrence

def raw (m n k : ℕ) (z : ℕ × ℕ) : ℤ × ℤ :=
  (coeff k (z.2 - 1) * ↑(m + z.1), coeff k (z.1 - 1) * ↑(n + z.2))

def point (m n k : ℕ) (z : ℕ × ℕ) : ℤ × ℤ :=
  let w := raw m n k z
  let r : ℤ := w.1.gcd w.2
  (w.1 / r, w.2 / r)

private lemma positive_gcd {k : ℕ} {z : ℕ × ℕ} (m n : ℕ) (hz : z ∈ grid k) :
    0 < (raw m n k z).1.gcd (raw m n k z).2 := by
  obtain ⟨hi,_⟩ := mem_Ioc.mp (mem_product.mp hz).1
  obtain ⟨_,hj⟩ := mem_Ioc.mp (mem_product.mp hz).2
  rw [Int.gcd_eq_natAbs]
  apply Nat.gcd_pos_of_pos_left
  apply Int.natAbs_pos.mpr
  have := Nat.choose_pos (show z.2 - 1 ≤ k - 1 by omega)
  simp only [raw,coeff]
  exact mul_ne_zero (mul_ne_zero (by simp) (by positivity)) (by positivity)

theorem primitive_point {k : ℕ} {z : ℕ × ℕ} (m n : ℕ) (hz : z ∈ grid k) :
    IsCoprime (point m n k z).1 (point m n k z).2 :=
  Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd (positive_gcd m n hz))

theorem sample {m n k A B : ℕ} {z : ℕ × ℕ} (hz : z ∈ grid k)
    (he : prodI m k * A = prodI n k * B) :
    (A : ℤ) * (point m n k z).1 ≡ B * (point m n k z).2 [ZMOD (packet m n k z : ℤ)] := by
  obtain ⟨hi,hi'⟩ := mem_Ioc.mp (mem_product.mp hz).1
  obtain ⟨hj,hj'⟩ := mem_Ioc.mp (mem_product.mp hz).2
  have hx : m + (z.1 - 1) + 1 = m + z.1 := by omega
  have hy : n + (z.2 - 1) + 1 = n + z.2 := by omega
  have dx : cell m n z ∣ m + (z.1 - 1) + 1 := by rw [hx]; exact Nat.gcd_dvd_left _ _
  have dy : cell m n z ∣ n + (z.2 - 1) + 1 := by rw [hy]; exact Nat.gcd_dvd_right _ _
  obtain ⟨v,hv,hv'⟩ := member_unit (by omega : z.1 - 1 < k) dx
  obtain ⟨w,hw,hw'⟩ := member_unit (by omega : z.2 - 1 < k) dy
  rw [hx] at hv
  rw [hy] at hw
  let P := point m n k z
  let R := raw m n k z
  let r : ℤ := R.1.gcd R.2
  have hr : r ≠ 0 := by unfold r R; exact_mod_cast (positive_gcd m n hz).ne'
  have ha : r * P.1 = R.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hb : r * P.2 = R.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have ht : (A : ℤ) * P.1 * v = B * P.2 * w := by
    apply mul_left_cancel₀ hr
    rw [← mul_assoc,mul_left_comm r,ha,← mul_assoc r,mul_left_comm r,hb]
    simp only [R,raw]
    linear_combination coeff k (z.1 - 1) * coeff k (z.2 - 1) * ratio he -
      (A : ℤ) * coeff k (z.2 - 1) * hv + (B : ℤ) * coeff k (z.1 - 1) * hw
  have h₁ := hv'.mul_left ((A : ℤ) * P.1)
  have h₂ := hw'.mul_left ((B : ℤ) * P.2)
  rw [mul_one,ht] at h₁
  rw [mul_one] at h₂
  exact h₁.symm.trans h₂

def eval (v w : ℤ) (P : ℤ × ℤ) := v * P.1 - w * P.2

def fits (m n k : ℕ) (S : Finset (ℕ × ℕ)) (A B : ℕ) : Prop :=
  ∀ z ∈ S, (A : ℤ) * (point m n k z).1 ≡ B * (point m n k z).2
    [ZMOD (packet m n k z : ℤ)]

theorem gcd_all {m n k A B : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hf : fits m n k S A B) (hc : A.Coprime B) (v w : ℤ) :
    (Overlap.mass m n k S).gcd (v * B - w * A).natAbs =
      ∏ z ∈ S, (packet m n k z).gcd (eval v w (point m n k z)).natAbs := by
  rw [mass_gcd hs]
  apply prod_congr rfl
  intro z hz
  simpa only [eval,neg_mul,← sub_eq_add_neg] using
    (forms_eq (primitive_point m n (hs hz)) hc.isCoprime (hf z hz) v (-w)).symm

def probe (rev : Bool) (m n k j : ℕ) : ℤ × ℤ :=
  let d := (m : ℤ) - n
  let X := center m n k
  if rev then (f (k : ℤ) X d j, (-1 : ℤ) ^ k * f (k : ℤ) (-X) d j)
  else (f (k : ℤ) d X j, f (k : ℤ) (-d) X j)

theorem step_gcd {m n k : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (he : lcmInterval m k = lcmInterval n k) (rev : Bool) (j : ℕ) :
    let V := probe rev m n k j
    let T := State.value rev m n k (Period.coef n m k) (Period.coef m n k) j
    (Overlap.mass m n k S).gcd T.natAbs =
      ∏ z ∈ S, (packet m n k z).gcd (eval V.1 V.2 (point m n k z)).natAbs := by
  have hf : fits m n k S (Period.coef n m k) (Period.coef m n k) :=
    fun _ hz ↦ sample (hs hz) ((Period.exact_ratio m n k).mp he)
  let V := probe rev m n k j
  have hh := gcd_all hs hf (Period.coprime n m k) V.1 V.2
  have ht : State.value rev m n k (Period.coef n m k) (Period.coef m n k) j =
      V.1 * Period.coef m n k - V.2 * Period.coef n m k := by
    cases rev <;> simp [V,probe,State.value,Reflect.F,E,err] <;> ring
  dsimp only
  rw [ht]
  exact hh

theorem determinant {m n k A B C D : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) (hf : fits m n k S A B) (hg : fits m n k S C D) (hc : A.Coprime B) :
    C * B ≡ D * A [MOD Overlap.mass m n k S] := by
  have hh := gcd_all hs hf hc C D
  have hz : (Overlap.mass m n k S).gcd ((C : ℤ) * B - D * A).natAbs =
      Overlap.mass m n k S := by
    rw [hh]
    apply prod_congr rfl
    intro z he
    exact Nat.gcd_eq_left (Int.natCast_dvd.mp (hg z he).symm.dvd)
  have hd := Int.natCast_dvd.mpr (Nat.gcd_eq_left_iff_dvd.mp hz)
  have ht := (Int.modEq_iff_dvd.mpr hd).symm
  exact_mod_cast ht

/-- 不知道区间是否碰撞也能检验候选的唯一性。 -/
def allowed (T A B : ℕ) : Prop := 0 < A ∧ A < B ∧ A.Coprime B ∧ A * B ≤ T

private lemma small {T A B C D W : ℕ} (ha : allowed T A B) (hc : allowed T C D)
    (hw : T ^ 3 ≤ W ^ 2) : C * B < W := by
  obtain ⟨hA,hB,_,h₁⟩ := ha
  obtain ⟨hC,hD,_,h₂⟩ := hc
  have hb := (Nat.le_mul_of_pos_left _ hA).trans h₁
  have ht : C ^ 2 < T := by rw [sq]; exact (Nat.mul_lt_mul_of_pos_left hD hC).trans_le h₂
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ < T * B ^ 2 := Nat.mul_lt_mul_of_pos_right ht (pow_pos (by omega) _)
    _ ≤ T * T ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
    _ = T ^ 3 := by ring
    _ ≤ W ^ 2 := hw

theorem unique {m n k A B C D T : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) (hw : T ^ 3 ≤ (Overlap.mass m n k S) ^ 2)
    (ha : allowed T A B) (hc : allowed T C D)
    (hf : fits m n k S A B) (hg : fits m n k S C D) : A = C ∧ B = D := by
  have he : C * B = D * A := (determinant hs hf hg ha.2.2.1).eq_of_lt_of_lt
    (small ha hc hw) (by rw [mul_comm]; exact small hc ha hw)
  have ha' := ha.2.2.1.dvd_of_dvd_mul_right (show A ∣ C * B by rw [he]; exact dvd_mul_left _ _)
  have hc' := hc.2.2.1.dvd_of_dvd_mul_left (show C ∣ D * A by rw [← he]; exact dvd_mul_right _ _)
  have ht := Nat.dvd_antisymm ha' hc'
  rw [← ht,mul_comm D] at he
  exact ⟨ht,Nat.eq_of_mul_eq_mul_left ha.1 he⟩

theorem identify {m n k d X A B : ℕ} {S : Finset (ℕ × ℕ)}
    (hm : m = n + d) (hx : X = m + n + k + 1) (hk : 0 < k) (hd : k ≤ d)
    (hs : S ⊆ grid k) (hw : Period.budget k d X ^ 3 ≤ (Overlap.mass m n k S) ^ 2)
    (ha : allowed (Period.budget k d X) A B) (hf : fits m n k S A B)
    (he : lcmInterval m k = lcmInterval n k) :
    A = Period.coef n m k ∧ B = Period.coef m n k := by
  have hc : allowed (Period.budget k d X) (Period.coef n m k) (Period.coef m n k) :=
    ⟨Period.coef_pos _ _ _,Period.strict hk (by omega) he,Period.coprime _ _ _,
     Nat.le_of_dvd (Period.budget_pos _ _ _) (Period.squeeze hm hx (by omega) hk)⟩
  exact unique hs hw ha hc hf
    (fun _ hz ↦ sample (hs hz) ((Period.exact_ratio m n k).mp he))

end Erdos677.Readout
