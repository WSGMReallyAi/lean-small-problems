module

public import LeanSmallProblems.Erdos677.Row

/-!
# Erdős 677 的正反两项消元

用同一对互素系数连接正反两列。两条线的约化商的最大公因数
必须整除一个只依赖长度、偏移及步数的整数。
-/

@[expose] public section
namespace Erdos677.Minor
open Recurrence Diagonal

def det (k : ℕ) (d X : ℤ) (i j : ℕ) :=
  f (k : ℤ) d X i * ((-1 : ℤ) ^ k * f (k : ℤ) (-X) d j) -
    f (k : ℤ) (-d) X i * f (k : ℤ) X d j

theorem recover {m n k A B i j : ℕ}
    (h : det k ((m : ℤ) - n) (center m n k) i j ≠ 0) :
    let u := Readout.probe false m n k i
    let v := Readout.probe true m n k j
    let D := det k ((m : ℤ) - n) (center m n k) i j
    let e := E m n k A B i
    let g := Reflect.F m n k A B j
    (v.1 * e - u.1 * g) / D = (A : ℤ) ∧ (v.2 * e - u.2 * g) / D = (B : ℤ) := by
  dsimp only
  constructor <;> apply Int.ediv_eq_of_eq_mul_right h <;>
    simp [Readout.probe,E,Reflect.F,err,det] <;> ring

theorem first (k : ℕ) (d X : ℤ) :
    det k d X 1 1 = if Even k then 2 * k * (X ^ 2 - d ^ 2)
      else 2 * d * X * ((k : ℤ) ^ 2 - 1) := by
  split
  · rename_i h
    simp only [det,f,h.neg_one_pow]
    ring
  · rename_i h
    simp only [det,f,(Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

theorem first_pos {m n k : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m) :
    0 < det k ((m : ℤ) - n) (center m n k) 1 1 := by
  rw [first]
  unfold center
  split
  · rw [sq_sub_sq]
    exact mul_pos (by positivity) (mul_pos (by omega) (by omega))
  · rw [show (k : ℤ) ^ 2 - 1 = (k - (1 : ℤ)) * (k + (1 : ℤ)) by ring]
    exact mul_pos (mul_pos (mul_pos (by decide) (by omega)) (by omega))
      (mul_pos (by omega) (by omega))

private theorem common_det {m n k A B i j : ℕ} {q : ℤ}
    (hc : A.Coprime B) (he : q ∣ E m n k A B i) (hf : q ∣ Reflect.F m n k A B j) :
    q ∣ det k ((m : ℤ) - n) (center m n k) i j := by
  let u := Readout.probe false m n k i
  let v := Readout.probe true m n k j
  let D := det k ((m : ℤ) - n) (center m n k) i j
  have ha : q ∣ D * A := by
    convert dvd_sub (dvd_mul_of_dvd_right he v.1) (dvd_mul_of_dvd_right hf u.1) using 1
    simp [v,u,Readout.probe,E,Reflect.F,err,D,det]; ring
  have hb : q ∣ D * B := by
    convert dvd_sub (dvd_mul_of_dvd_right he v.2) (dvd_mul_of_dvd_right hf u.2) using 1
    simp [v,u,Readout.probe,E,Reflect.F,err,D,det]; ring
  obtain ⟨r,s,hrs⟩ := hc.isCoprime
  change q ∣ D
  convert dvd_add (dvd_mul_of_dvd_right ha r) (dvd_mul_of_dvd_right hb s) using 1
  linear_combination -D * hrs

private lemma congr_f {d X a b q : ℤ} (hd : d ≡ a [ZMOD q]) (hx : X ≡ b [ZMOD q])
    (k : ℤ) (i : ℕ) : f k d X i ≡ f k a b i [ZMOD q] := by
  induction i using Nat.twoStepInduction with
  | zero => exact Int.ModEq.refl _
  | one => exact (hd.mul_left k).sub hx
  | more i h₁ h₂ =>
    simp only [f]
    exact ((((hd.pow 2).sub (Int.ModEq.refl _)).mul_left _).mul h₁).sub ((hx.mul_left _).mul h₂)

theorem local_det {m n k i j : ℕ} {q a b : ℤ}
    (hd : (m : ℤ) - n ≡ a [ZMOD q]) (hx : center m n k ≡ b [ZMOD q])
    (hu : q ∣ E m n k (Period.coef n m k) (Period.coef m n k) i)
    (hv : q ∣ Reflect.F m n k (Period.coef n m k) (Period.coef m n k) j) :
    q ∣ det k a b i j := by
  have hh := common_det (Period.coprime _ _ _) hu hv
  have ht : det k ((m : ℤ) - n) (center m n k) i j ≡ det k a b i j [ZMOD q] :=
    ((congr_f hd hx _ _).mul ((congr_f hx.neg hd _ _).mul_left _)).sub
      ((congr_f hd.neg hx _ _).mul (congr_f hx hd _ _))
  exact ht.dvd_iff.mp hh

/-- 两条线由各自的有符号偏移独立选择。 -/
def gap (d n k : ℕ) (δ : ℤ) :=
  if 0 ≤ δ then residual (d + δ.natAbs) n (k - δ.natAbs)
  else residual (d - δ.natAbs) (n + δ.natAbs) (k - δ.natAbs)

def sumLine (X n k : ℕ) (ν : ℤ) :=
  if 0 ≤ ν then residual (X + ν.natAbs) (n + ν.natAbs) (k - ν.natAbs)
  else residual (X - ν.natAbs) n (k - ν.natAbs)

private lemma gap_data {m n k d A B i : ℕ} {δ : ℤ} (hm : m = n + d)
    (hd : k ≤ d) (he : prodI m k * A = prodI n k * B)
    (ht : δ.natAbs ≤ k) (hi : δ.natAbs ≤ i) :
    (gap d n k δ : ℤ) ∣ (m : ℤ) - n + δ ∧ (gap d n k δ : ℤ) ∣ E m n k A B i := by
  unfold gap
  split
  · refine ⟨?_,plus_dvd hm he ht hi⟩
    rw [show (m : ℤ) - n + δ = ↑(d + δ.natAbs) by omega]
    exact_mod_cast residual_dvd _ _ _
  · refine ⟨?_,minus_dvd hm he ht (ht.trans hd) hi⟩
    rw [show (m : ℤ) - n + δ = ↑(d - δ.natAbs) by omega]
    exact_mod_cast residual_dvd _ _ _

private lemma sum_data {m n k X A B j : ℕ} {ν : ℤ} (hx : X = m + n + k + 1)
    (hm : n + k < m) (he : prodI m k * A = prodI n k * B)
    (ht : ν.natAbs ≤ k) (hj : ν.natAbs ≤ j) :
    (sumLine X n k ν : ℤ) ∣ center m n k + ν ∧
    (sumLine X n k ν : ℤ) ∣ Reflect.F m n k A B j := by
  subst X
  unfold sumLine
  split
  · refine ⟨?_,Reflect.plus_dvd hm he ht hj⟩
    rw [show center m n k + ν = ↑(m + n + k + 1 + ν.natAbs) by unfold center; omega]
    exact_mod_cast residual_dvd _ _ _
  · refine ⟨?_,Reflect.minus_dvd hm he ht hj⟩
    rw [show center m n k + ν = ↑(m + n + k + 1 - ν.natAbs) by unfold center; omega]
    exact_mod_cast residual_dvd _ _ _

theorem cross_dvd {m n k d X i j : ℕ} {δ ν : ℤ} (hm : m = n + d)
    (hx : X = m + n + k + 1) (hd : k < d) (he : lcmInterval m k = lcmInterval n k)
    (hδ : δ.natAbs ≤ k) (hν : ν.natAbs ≤ k) (hi : δ.natAbs ≤ i) (hj : ν.natAbs ≤ j) :
    (gap d n k δ).gcd (sumLine X n k ν) ∣ (det k (-δ) (-ν) i j).natAbs := by
  have hp := (Period.exact_ratio m n k).mp he
  obtain ⟨ha,hu⟩ := gap_data hm hd.le hp hδ hi
  obtain ⟨hb,hv⟩ := sum_data hx (by omega) hp hν hj
  have h₁ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (gap d n k δ) (sumLine X n k ν))
  have h₂ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (gap d n k δ) (sumLine X n k ν))
  apply Int.natCast_dvd.mp
  apply local_det _ _ (h₁.trans hu) (h₂.trans hv)
  · symm
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact h₁.trans ha
  · symm
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact h₂.trans hb

/-- 奇数长度时，四种邻项组合都满足同一个与 m,n 无关的整除界。 -/
theorem odd_neighbors {m n k d X : ℕ} {δ ν : ℤ} (hm : m = n + d)
    (hx : X = m + n + k + 1) (hd : k < d) (he : lcmInterval m k = lcmInterval n k)
    (hk : Odd k) (hδ : δ.natAbs = 1) (hν : ν.natAbs = 1) :
    (gap d n k δ).gcd (sumLine X n k ν) ∣ 2 * (k ^ 2 - 1) := by
  have hp : 1 ≤ k := by rw [Nat.odd_iff] at hk; omega
  have hh := cross_dvd hm hx hd he (hδ.le.trans hp) (hν.le.trans hp) hδ.le hν.le
  have ht : 0 ≤ (k : ℤ) ^ 2 - 1 := by nlinarith
  rw [first,ite_eq_right (Nat.not_even_iff_odd.mpr hk),Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_neg,hδ,hν,mul_one,mul_one] at hh
  have hs : ((k : ℤ) ^ 2 - 1).natAbs = k ^ 2 - 1 := by
    have hp2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hp
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ℤ), ← Nat.cast_sub hp2, Int.natAbs_natCast]
  rw [hs] at hh
  exact hh

end Erdos677.Minor
