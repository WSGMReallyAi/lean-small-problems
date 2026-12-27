module

public import LeanSmallProblems.Erdos677.RaySecant

/-!
# 两个候选共用单位部分时的精度与间距

两边共同的单位部分保留函数值同余的全部精度。其余部分由两个候选的
最小公倍数吸收。由此得到任意精度下的统一整除式。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial

variable {S x y a b c d e : ℕ} {R : ℤ} {F : ℤ[X]}

/-- 在共同单位部分上，函数值和自变量有完全相同的同余精度。 -/
theorem rootSplit.common_fibre (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hs : 0 < S) (e : ℕ) :
    (↑(b.gcd d ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ) ↔
      (↑(b.gcd d ^ e : ℕ) : ℤ) ∣ (y : ℤ) - x := by
  let t := b.gcd d
  have hb : t ∣ b := Nat.gcd_dvd_left _ _
  have hd : t ∣ d := Nat.gcd_dvd_right _ _
  have hm : t ∣ S := hb.trans ((dvd_mul_left _ _).trans h.1.dvd)
  have hx := (Int.natCast_dvd_natCast.mpr hb).trans h.2.2.2.1
  have hy := (Int.natCast_dvd_natCast.mpr hd).trans h'.2.2.2.1
  have hxy := dvd_sub hy hx
  rw [sub_sub_sub_cancel_right] at hxy
  obtain ⟨w,_,hw,he⟩ := secant_spec F x y
  have hh := dvd_add (hxy.trans hw) (hx.trans (sub_dvd_eval_sub _ _ F.derivative))
  rw [sub_add_sub_cancel] at hh
  have hc : t.Coprime w.natAbs := by
    apply Nat.coprime_of_dvd
    intro l hl hlt hlw
    have hr : ¬ (l : ℤ) ∣ R := fun hlR ↦ hl.not_dvd_one
      ((Nat.dvd_gcd (hlt.trans hb) (Int.natCast_dvd.mp hlR)).trans h.coprime_root.gcd_eq_one.dvd)
    apply ht.simple hl (hlt.trans hm) hr
    have hv := dvd_sub (Int.natCast_dvd.mpr hlw)
      ((Int.natCast_dvd_natCast.mpr hlt).trans hh)
    rwa [sub_sub_cancel] at hv
  rw [he _ (pow_pos (Nat.pos_of_dvd_of_pos hm hs) e), (hc.pow_left e).gcd_eq_one, Nat.div_one]

/-- 两个零分支由同一个公倍数覆盖即可，无需将它们相乘。 -/
theorem rootSplit.cover_lcm (h : rootSplit S R x a b) (h' : rootSplit S R y c d) :
    S ∣ x.lcm y * b.gcd d := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd
    (h.1.symm.dvd.trans (Nat.mul_dvd_mul_right (h.2.2.1.trans (Nat.dvd_lcm_left _ _)) _))
    (h'.1.symm.dvd.trans (Nat.mul_dvd_mul_right (h'.2.2.1.trans (Nat.dvd_lcm_right _ _)) _))

/-- 只须函数值之差被共同单位部分的 e 次幂整除。 -/
theorem rootSplit.gap_of_common (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hxy : x ≤ y) (hs : 0 < S)
    (hf : (↑(b.gcd d ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ)) :
    S ^ e ∣ x.lcm y ^ e * (y - x) := by
  have hh := (h.common_fibre h' ht hs e).mp hf
  rw [← Nat.cast_sub hxy, Int.natCast_dvd_natCast] at hh
  have hd := pow_dvd_pow_of_dvd (h.cover_lcm h') e
  rw [mul_pow] at hd
  exact hd.trans (Nat.mul_dvd_mul_left _ hh)

/-- 乘积间距整除与共同单位部分上的函数值同余等价。
这里无需函数值之差在整个 S 的幂上消失。 -/
theorem rootSplit.gap_iff_common (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hxy : x ≤ y) (hs : 0 < S) (e : ℕ) :
    S ^ e ∣ (x * y) ^ e * (y - x) ↔
      (↑(b.gcd d ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ) := by
  constructor
  · intro hd
    have hb := Nat.gcd_dvd_left b d
    have hc := (h.2.2.2.2.of_dvd_left hb).mul_right
      (h'.2.2.2.2.of_dvd_left (Nat.gcd_dvd_right b d))
    have hm : b.gcd d ∣ S := hb.trans ((dvd_mul_left _ _).trans h.1.dvd)
    rw [h.common_fibre h' ht hs e, ← Nat.cast_sub hxy, Int.natCast_dvd_natCast]
    exact ((hc.pow_left e).pow_right e).dvd_of_dvd_mul_left
      ((pow_dvd_pow_of_dvd hm e).trans hd)
  · intro hf
    exact (h.gap_of_common h' ht hxy hs hf).trans
      (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd (Nat.lcm_dvd_mul _ _) e) _)

/-- 最小公倍数与乘积两种间距检验在此处完全等价。 -/
theorem rootSplit.gap_lcm_iff_common (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hxy : x ≤ y) (hs : 0 < S) (e : ℕ) :
    S ^ e ∣ x.lcm y ^ e * (y - x) ↔
      (↑(b.gcd d ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ) :=
  ⟨fun hd ↦ (h.gap_iff_common h' ht hxy hs e).mp
    (hd.trans (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd (Nat.lcm_dvd_mul _ _) e) _)),
    h.gap_of_common h' ht hxy hs⟩

theorem rootSplit.gap_lcm_dvd (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hxy : x < y) (hs : 0 < S)
    (hf : (↑(S ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ)) :
    S ^ e ∣ x.lcm y ^ e * (y - x) := by
  have hd : b.gcd d ∣ S := (Nat.gcd_dvd_left _ _).trans ((dvd_mul_left _ _).trans h.1.dvd)
  exact h.gap_of_common h' ht hxy.le hs
    ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow_of_dvd hd e)).trans hf)

/-- 任意精度的乘积与间距整除式，不要求两侧的单位部分互素。 -/
theorem rootSplit.gap_dvd (h : rootSplit S R x a b) (h' : rootSplit S R y c d)
    (ht : linearTail F S R) (hxy : x < y) (hs : 0 < S)
    (hf : (↑(S ^ e : ℕ) : ℤ) ∣ F.eval (y : ℤ) - F.eval (x : ℤ)) :
    S ^ e ∣ (x * y) ^ e * (y - x) :=
  (h.gap_lcm_dvd h' ht hxy hs hf).trans
    (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd (Nat.lcm_dvd_mul _ _) e) _)

end Erdos677.Ray
