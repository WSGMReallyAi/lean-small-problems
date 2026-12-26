module

public import LeanSmallProblems.Erdos677.DirectionGap

/-!
# 用两起点的多项式关系处理方向判据漏掉的族

若 m=n+d，P(d)=c n，则格 (i,j) 的公因数整除 P(j−i)+c j。
逐行保留这些整数的最小公倍数。对平方关系再给出与 d 无关的显式截断。
-/

@[expose] public section
namespace Erdos677.GapFamily
open Finset Polynomial
open scoped Nat

variable {m n d k r i j H : ℕ} {P : ℤ[X]} {c : ℤ}

/-- 任意整数系数多项式，不要求各格的值非零。 -/
theorem cell_dvd (hm : m = n + d) (he : P.eval (d : ℤ) = c * n) (i j : ℕ) :
    (m + i).gcd (n+j) ∣ (P.eval ((j : ℤ) - i) + c * j).natAbs := by
  let g := (m + i).gcd (n+j)
  have hx : (g : ℤ) ∣ (m : ℤ)+i := by exact_mod_cast Nat.gcd_dvd_left (m + i) (n+j)
  have hy : (g : ℤ) ∣ (n : ℤ)+j := by exact_mod_cast Nat.gcd_dvd_right (m + i) (n+j)
  have hu : (g : ℤ) ∣ (j : ℤ)-i-d := by
    rw [show (j : ℤ)-i-d = n+j-((m : ℤ)+i) by omega]
    exact dvd_sub hy hx
  have hv := hu.trans (Polynomial.sub_dvd_eval_sub _ _ P)
  rw [he] at hv
  have hw := dvd_add hv (dvd_mul_of_dvd_right hy c)
  rw [show P.eval ((j : ℤ)-i) - c*n + c*(n+j) = P.eval ((j : ℤ)-i) + c*j by ring] at hw
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hw)

/-- 逐行保留完全不含未知起点的除数限制。 -/
theorem row_dvd (hm : m = n + d) (he : P.eval (d : ℤ) = c * n)
    (hx : m + i ∣ lcmInterval n k) :
    m + i ∣ (Ioc 0 k).lcm (fun j ↦ (P.eval ((j : ℤ) - i) + c * j).natAbs) := by
  apply (Cross.recover hx).symm.dvd.trans
  apply Finset.lcm_dvd
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hy₁.le
  exact (cell_dvd hm he i j).trans (Finset.dvd_lcm
    (f := fun j : ℕ ↦ (P.eval ((j : ℤ) - i) + c * j).natAbs) (mem_Ioc.mpr (by omega)))

/-- 任意两段长度。无零点时将多项式值的统一界传递到整段。 -/
theorem ceiling (hm : m = n + d) (he : P.eval (d : ℤ) = c * n)
    (hd : lcmInterval m r ∣ lcmInterval n k)
    (hh : ∀ i ∈ Ioc 0 r, ∀ j ∈ Ioc 0 k,
      (P.eval ((j : ℤ) - i) + c * j).natAbs ∈ Ioc 0 H) :
    lcmInterval m r ∣ Nat.lcmUpto H := by
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx₁.le
  apply (row_dvd hm he ((dvd_lcmInterval hx₁ hx₂).trans hd)).trans
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hh i (mem_Ioc.mpr (by omega)) j hj)
  exact Cross.upto h₁ h₂

/-- 二次关系允许非负余量 w。 -/
theorem quadratic {a w : ℕ} (hm : m = n + d) (ha : 0 < a) (he : d ^ 2 + w = a * n)
    (hd : lcmInterval m k ∣ lcmInterval n k) :
    lcmInterval m k ∣ Nat.lcmUpto ((k - 1)^2 + w + a * k) := by
  have hp : ((X : ℤ[X])^2 + C (w : ℤ)).eval (d : ℤ) = (a : ℤ) * n := by
    rw [eval_add,eval_pow,eval_X,eval_C]
    exact_mod_cast he
  apply ceiling hm hp hd
  intro i hi j hj
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  rw [eval_add,eval_pow,eval_X,eval_C,mem_Ioc]
  have hb : |(j : ℤ)-i| ≤ ↑(k-1 : ℕ) := by rw [abs_le]; omega
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,← Nat.cast_pow] at hs
  have hle : (a : ℤ)*j ≤ a * k := by gcongr
  have hpos : 0 < (a : ℤ)*j := by positivity
  have := sq_nonneg ((j : ℤ)-i)
  omega

private lemma factorial {k : ℕ} (hk : 2 ≤ k) : 4 * (k-1)! ≤ k^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.succ_sub_one, pow_succ, ← Nat.mul_factorial_pred (by omega : k ≠ 0),mul_left_comm]
    rw [mul_comm k]
    exact Nat.mul_le_mul (ih.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)

/-- 二次族 d²=kn 的高度。 -/
theorem square_height (hk : 2 ≤ k) (hm : m = n + d) (he : d ^ 2 = k * n)
    (hd : lcmInterval m k ∣ lcmInterval n k) :
    m + 1 ≤ k * 4 ^ (2 * (k - 1)) := by
  have hk' : 0 < k := by omega
  have hl := quadratic hm hk' (w := 0) (by simpa) hd
  have hf := prod_dvd_factorial_mul_lcmInterval' hk' m
  rw [prod_Ioc_eq_prodI] at hf
  apply (Nat.pow_le_pow_iff_left hk'.ne').mp
  rw [mul_pow,← pow_mul]
  apply (pow_le_prodI m k).trans
  apply (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _)) hf).trans
  have ht := (Nat.le_of_dvd (Nat.lcmUpto_pos _) hl).trans (lcmUpto_le_four_pow _)
  rw [show (k - 1)^2 + 0 + k*k = 2*(k-1)*k + 1 by
    have hu : k = k-1+1 := by omega
    set z := k-1
    rw [hu]; ring, pow_succ] at ht
  apply (Nat.mul_le_mul_left _ ht).trans
  rw [mul_comm _ 4,← mul_assoc,mul_comm _ 4]
  exact Nat.mul_le_mul_right _ (factorial hk)

/-- 上一轮无可用方向的起点族，每个 k 只剩有界的参数。 -/
theorem cutoff {b : ℕ} (hk : 2 ≤ k) :
    let q := (b + 1) * k
    let n := (b + 1) * q
    let m := (b + 2) * q
    lcmInterval m k ∣ lcmInterval n k → b + 1 < 4 ^ (k - 1) := by
  intro q n m hd
  have hu := square_height hk (show m = n + q by unfold m n; ring)
    (by unfold n q; ring) hd
  by_contra! h
  have hh := Nat.pow_le_pow_left h 2
  rw [← pow_mul,mul_comm (k-1)] at hh
  have hm : k*(b+1)^2 ≤ m := by
    unfold m q
    nlinarith
  exact hu.not_gt ((Nat.mul_le_mul_left k hh).trans_lt (Nat.lt_succ_of_le hm))

end Erdos677.GapFamily
