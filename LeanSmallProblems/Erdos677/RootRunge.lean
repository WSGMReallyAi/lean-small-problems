module

public import LeanSmallProblems.Erdos677.RootApprox
public import LeanSmallProblems.Erdos677.RootChart

/-!
# 周期系数比为真幂时的全部高度终止

整数差不为零时用离散性，为零时看非零低次余式的首项。
两个分支由一个连续函数的零点集同时承载。
-/

@[expose] public section
namespace Erdos677.RootRunge
open Polynomial Finset RootChart ContactInfinity
noncomputable section

variable {a b s k m n : ℕ} {Q R : ℤ[X]}

def delta (a b s : ℕ) (R : ℤ[X]) (z : ℝ × ℝ) :=
  (b : ℝ) ^ s * part R z.1 z.2 - (a : ℝ) ^ s * part R z.1 1

def slope (a b s : ℕ) (Q : ℤ[X]) (z : ℝ × ℝ) :=
  secant s (a * part Q z.1 1) (b * part Q z.1 z.2)

def test (a b s : ℕ) (Q R : ℤ[X]) (z : ℝ × ℝ) :=
  delta a b s R z * max (|slope a b s Q z| -
    |z.1 ^ (Q.natDegree * (s-1) - R.natDegree) * delta a b s R z|) 0

lemma identity (he : prodI m k * a ^ s = prodI n k * b ^ s)
    (hr : R = RootApprox.rem (Path.block k X) Q s) :
    ((a : ℤ) * Q.eval (m : ℤ)) ^ s - ((b : ℤ) * Q.eval (n : ℤ)) ^ s =
      (b : ℤ)^s * R.eval (n : ℤ) - (a : ℤ)^s * R.eval (m : ℤ) := by
  have ht : (prodI m k : ℤ) * (a : ℤ)^s = (prodI n k : ℤ) * (b : ℤ)^s := by exact_mod_cast he
  rw [hr,RootApprox.rem,eval_sub,eval_mul,eval_C,Path.value (eval_X (x := (n : ℤ))),
    eval_pow,eval_sub,eval_mul,eval_C,Path.value (eval_X (x := (m : ℤ))),eval_pow,
    mul_pow,mul_pow]
  linear_combination Q.leadingCoeff ^ s * ht

lemma passes (hm : 0 < m) (he : prodI m k * a ^ s = prodI n k * b ^ s)
    (hr : R = RootApprox.rem (Path.block k X) Q s)
    (hd : R.natDegree < Q.natDegree * (s - 1)) :
    test a b s Q R (1 / m, (n : ℝ) / m) = 0 := by
  let z := (a : ℤ) * Q.eval (m : ℤ) - (b : ℤ) * Q.eval (n : ℤ)
  let x := (a : ℝ) * part Q (1 / m) 1
  let y := (b : ℝ) * part Q (1 / m) ((n : ℝ) / m)
  let t := (m : ℝ)^Q.natDegree
  have hp : (m : ℝ) ≠ 0 := by positivity
  have hx : t*x = (((a : ℤ) * Q.eval (m : ℤ) : ℤ) : ℝ) := by
    have h := at_value Q hm m
    rw [div_self hp] at h
    unfold x t
    rw [mul_left_comm,h,Int.cast_mul,Int.cast_natCast]
  have hy : t*y = (((b : ℤ) * Q.eval (n : ℤ) : ℤ) : ℝ) := by
    unfold y t
    rw [mul_left_comm,at_value Q hm n,Int.cast_mul,Int.cast_natCast]
  have hz : (z : ℝ) = t*x - t*y := by rw [hx,hy]; exact Int.cast_sub ..
  apply discrete (z := z) (by positivity : 0 < (m : ℝ)) hd
  have h := at_value R hm m
  rw [div_self hp] at h
  change (m : ℝ) ^ (Q.natDegree * (s-1)) * secant s x y * z = _
  rw [pow_mul,← scale, hz, secant_mul, hx, hy]
  dsimp only [delta]
  rw [mul_sub,mul_left_comm _ ((b : ℝ) ^ s),mul_left_comm _ ((a : ℝ) ^ s),h,at_value R hm n]
  exact_mod_cast identity he hr

lemma fails (hs : 1 < s) (ha : 0 < a) (hb : a < b)
    (hq : Q ≠ 0) (hr : R ≠ 0) (hd : R.natDegree < Q.natDegree * (s - 1))
    {t : ℝ} (ht : 0 ≤ t) (he : (a : ℝ) ^ s = (b : ℝ) ^ s * t ^ (Q.natDegree * s)) :
    test a b s Q R (0,t) ≠ 0 := by
  have hp : 0 < (a : ℝ) := by positivity
  have hb' : (a : ℝ) < b := by exact_mod_cast hb
  have hm : 0 < t := ht.lt_of_ne (by
    intro h; rw [← h,zero_pow (by
      have : 0 < Q.natDegree := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hd; omega)
      exact (Nat.mul_pos this (by omega)).ne'),mul_zero] at he
    exact (pow_pos hp s).ne' he)
  have hl : t < 1 := by
    by_contra! h
    have hw := (pow_lt_pow_left₀ hb' hp.le (by omega : s ≠ 0)).trans_le
      (le_mul_of_one_le_right (by positivity : 0 ≤ (b : ℝ) ^ s)
        (one_le_pow₀ (n := Q.natDegree * s) h))
    exact hw.ne he
  have hx : (a : ℝ) = b * t ^ Q.natDegree := by
    apply (pow_left_inj₀ hp.le (by positivity) (show s ≠ 0 by omega)).mp
    rwa [mul_pow,← pow_mul]
  have hf : slope a b s Q (0,t) ≠ 0 := by
    dsimp only [slope]
    rw [edge,edge,one_pow,mul_one]
    convert same (by omega : 0 < s) (mul_ne_zero hp.ne'
      (show (Q.leadingCoeff : ℝ) ≠ 0 by exact_mod_cast leadingCoeff_ne_zero.mpr hq)) using 2
    rw [hx]
    ring
  have hg : delta a b s R (0,t) ≠ 0 := by
    have hi : R.natDegree < Q.natDegree * s :=
      hd.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hu := pow_lt_pow_right_of_lt_one₀ hm hl hi
    have hn := (mul_lt_mul_of_pos_left hu (pow_pos (hp.trans hb') s)).ne'
    have hv : (R.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hr
    dsimp only [delta]
    rw [edge,edge,one_pow,mul_one,he,mul_left_comm _ (R.leadingCoeff : ℝ),
      mul_comm _ (R.leadingCoeff : ℝ),
      ← mul_sub]
    exact mul_ne_zero hv (sub_ne_zero.mpr hn)
  unfold test
  apply mul_ne_zero hg
  dsimp only
  rw [zero_pow (Nat.sub_pos_of_lt hd).ne',zero_mul,abs_zero,sub_zero,max_eq_left (abs_nonneg _)]
  exact abs_ne_zero.mpr hf


/-- 在非负实方向上控制整数解的所有高度，连同差恰好为零的分支。 -/
theorem bounded (hs : 1 < s) (ha : 0 < a) (hb : a < b) (hk : 0 < k) (hd : s ∣ k) :
    ∃ H : ℕ, ∀ m n, 0 < m → n ≤ m → prodI m k * a ^ s = prodI n k * b ^ s → m ≤ H := by
  let P := Path.block k X
  have hp : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)
  have he : P.natDegree = k := by
    unfold P Path.block
    rw [natDegree_prod _ _ (fun i _ => X_add_C_ne_zero _)]
    simp only [natDegree_X_add_C,sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul,mul_one]
  let l := k/s
  have hl : l * s = k := Nat.div_mul_cancel hd
  have hpos : 0 < l := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hl; omega)
  obtain ⟨Q,hq,hr⟩ := RootApprox.approx hp hs hpos (he.trans hl.symm)
  let R := RootApprox.rem P Q s
  have hqn := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
  have hrn : R ≠ 0 := RootApprox.nonzero hk hs hqn
  rw [← hq] at hr hl
  let f (z : ℝ × ℝ) := diff (a ^ s) (b ^ s) k (z.1,|z.2|)
  let g (z : ℝ × ℝ) := test a b s Q R (z.1,|z.2|)
  have hf : Continuous f := by unfold f diff scaled; fun_prop
  have hg : Continuous g := by unfold g test delta slope secant part; fun_prop
  have ht (t : ℝ) (h : f (0,t) = 0) : g (0,t) ≠ 0 := by
    apply fails hs ha hb hqn hrn hr (abs_nonneg t)
    rw [hl]
    simpa [f,diff,scaled,sub_eq_zero] using h
  obtain ⟨H,hH⟩ := away hf hg ht
  refine ⟨H,fun m n hm hn h => hH m n hm hn ?_ ?_⟩
  · dsimp only [f]
    rw [abs_of_nonneg (by positivity)]
    exact ContactInfinity.on_curve hm h
  dsimp only [g]
  rw [abs_of_nonneg (by positivity)]
  exact passes hm h rfl hr

end
end Erdos677.RootRunge
