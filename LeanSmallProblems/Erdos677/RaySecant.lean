module

public import LeanSmallProblems.Erdos677.RayRecover

/-!
# 整数多项式在两个点之间的精确约束

差商保留了非单位情形的精度损失。若某个素数处导数可逆，差商在同一剩余类上也可逆。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial Finset

variable {M l e U S a b c d x y : ℕ} {R : ℤ} {F : ℤ[X]}

/-- 约去差商携带的全部公因子，包括非单位情形。 -/
theorem cancel_secant (hm : 0 < M) (z w : ℤ) :
    (M : ℤ) ∣ z * w ↔ (↑(M / M.gcd w.natAbs : ℕ) : ℤ) ∣ z := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natCast_dvd]
  have hg := Nat.gcd_pos_of_pos_left w.natAbs hm
  have hh : M.gcd w.natAbs * (z.natAbs * (w.natAbs / M.gcd w.natAbs)) =
      z.natAbs * w.natAbs := by
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have ha := Nat.mul_div_cancel' (Nat.gcd_dvd_left M w.natAbs)
  constructor
  · intro h
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [hh, ha]
  · intro h
    have h₁ := mul_dvd_mul_left (M.gcd w.natAbs) (dvd_mul_of_dvd_left h
      (w.natAbs / M.gcd w.natAbs))
    rwa [hh, ha] at h₁

/-- 同一个差商同时给出精确等式、导数剩余类和全部模数的等价判据。 -/
theorem secant_spec (F : ℤ[X]) (x y : ℤ) :
    ∃ w : ℤ, F.eval y - F.eval x = (y - x) * w ∧
      y - x ∣ w - F.derivative.eval x ∧
      ∀ M : ℕ, 0 < M → ((M : ℤ) ∣ F.eval y - F.eval x ↔
        (↑(M / M.gcd w.natAbs : ℕ) : ℤ) ∣ y - x) := by
  obtain ⟨v,hv⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add x (y - x)
  rw [add_sub_cancel] at hv
  let w := v * (y - x) + F.derivative.eval x
  have he : F.eval y - F.eval x = (y - x) * w := by
    unfold w
    linear_combination -hv
  refine ⟨w,he,⟨v,?_⟩,fun M hm ↦ ?_⟩
  · unfold w
    ring
  · rw [he, cancel_secant hm]

/-- 在一个简单剩余类内，任意有限精度的函数值同余等价于自变量同余。 -/
theorem simple_fibre {u v : ℤ} (hl : l.Prime) (hu : (l : ℤ) ∣ u - R)
    (hv : (l : ℤ) ∣ v - R) (hd : ¬ (l : ℤ) ∣ F.derivative.eval R) (e : ℕ) :
    (↑(l ^ e : ℕ) : ℤ) ∣ F.eval v - F.eval u ↔ (↑(l ^ e : ℕ) : ℤ) ∣ v - u := by
  obtain ⟨w,_,hw,h⟩ := secant_spec F u v
  have h₁ := dvd_sub hv hu
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := dvd_add (h₁.trans hw) (hu.trans (sub_dvd_eval_sub u R F.derivative))
  rw [sub_add_sub_cancel] at h₂
  have hc : l.Coprime w.natAbs := by
    apply hl.coprime_iff_not_dvd.mpr
    intro h₀
    apply hd
    have h₃ := dvd_sub (Int.natCast_dvd.mpr h₀) h₂
    rwa [sub_sub_cancel] at h₃
  rw [h _ (pow_pos hl.pos e), (hc.pow_left e).gcd_eq_one, Nat.div_one]

/-- 有限精度已经足以分开两个不同候选的单位侧。精度只在共同素因子上要求。 -/
theorem rootSplit.disjoint_units (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hx : x ≤ U) (hy : y ≤ U) (hne : x ≠ y)
    (hp : ∀ l : ℕ, l.Prime → l ∣ b → l ∣ d → ∃ e : ℕ, U < l ^ e ∧
      (↑(l ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ)) :
    b.Coprime d := by
  apply Nat.coprime_of_dvd
  intro l hl hb hd
  obtain ⟨e,he,hf⟩ := hp l hl hb hd
  have hs := hb.trans ((dvd_mul_left _ _).trans h.1.dvd)
  have hr : ¬ (l : ℤ) ∣ R := fun hr ↦
    hl.not_dvd_one ((Nat.dvd_gcd hb (Int.natCast_dvd.mp hr)).trans h.coprime_root.gcd_eq_one.dvd)
  have hv := (simple_fibre hl ((Int.natCast_dvd_natCast.mpr hb).trans h.2.2.2.1)
    ((Int.natCast_dvd_natCast.mpr hd).trans h'.2.2.2.1) (ht.simple hl hs hr) e).mp hf
  exact hne ((Nat.modEq_iff_dvd.mpr hv).eq_of_lt_of_lt (hx.trans_lt he) (hy.trans_lt he))

/-- 两个单位侧不交时，一个候选必须吸收另一个候选的全部单位侧。 -/
theorem rootSplit.cross_dvd (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (hc : b.Coprime d) : b ∣ y ∧ S ∣ x * y := by
  have hb : b ∣ c * d := h'.1.symm ▸ (show b ∣ S from (dvd_mul_left _ _).trans h.1.dvd)
  have hy := (hc.dvd_of_dvd_mul_right hb).trans h'.2.2.1
  exact ⟨hy, h.1.symm.dvd.trans (mul_dvd_mul h.2.2.1 hy)⟩

/-- 只检查有限精度也能用二次界得到唯一性。 -/
theorem rootSplit.unique_precision (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hx : 0 < x ∧ x ≤ U) (hy : 0 < y ∧ y ≤ U) (hs : U ^ 2 ≤ S)
    (hp : ∀ l : ℕ, l.Prime → l ∣ b → l ∣ d → ∃ e : ℕ, U < l ^ e ∧
      (↑(l ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ)) :
    x = y := by
  by_contra hne
  have hc := h.disjoint_units h' ht hx.2 hy.2 hne hp
  have hh := hs.trans (Nat.le_of_dvd (Nat.mul_pos hx.1 hy.1) (h.cross_dvd h' hc).2)
  rw [sq] at hh
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hh.not_gt ((Nat.mul_lt_mul_of_pos_right (hlt.trans_le hy.2) hy.1).trans_le
      (Nat.mul_le_mul_left _ hy.2))
  · exact hh.not_gt ((Nat.mul_lt_mul_of_pos_left (hgt.trans_le hx.2) hx.1).trans_le
      (Nat.mul_le_mul_right _ hx.2))

end Erdos677.Ray
