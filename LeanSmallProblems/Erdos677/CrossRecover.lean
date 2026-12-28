module

public import LeanSmallProblems.Erdos677.CrossStrip

/-!
# 真实区间的一层符号恢复及行列相容性

配对只涉及下标。恢复数据读出剥层后的下标差、系数、交点模四和行列边界。
-/

@[expose] public section
namespace Erdos677.CrossRecover
open Finset Period RoughGrid CrossSymbol CrossMatrix SignTurn CrossStrip
open scoped NumberTheorySymbols
variable {m n k i j p D : ℕ}

lemma squarefree (hk : 2 ≤ k) (hp : p.Prime) (hl : k < 2 * p)
    (hd : p ∣ D) (hu : D ∣ Nat.lcmUpto k) : ¬ p ∣ D / p := by
  intro hh
  have ht : p^2 ∣ Nat.lcmUpto k := by
    apply dvd_trans _ hu
    rw [sq]
    exact (Nat.mul_dvd_mul_left p hh).trans (Nat.mul_div_cancel' hd).dvd
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
    Nat.factorization_lcmUpto _ hp, Nat.le_log_iff_pow_le hp.one_lt (by omega)] at ht
  have := hp.two_le
  nlinarith

lemma clean (hl : k < 2 * p) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (hne : i ≠ j)
    (hd : ((i : ℤ) - j).natAbs ≠ p) : ¬ p ∣ ((i : ℤ) - j).natAbs := by
  rintro ⟨t, ht⟩
  have := mem_Ioc.mp hi
  have := mem_Ioc.mp hj
  have hs : 2 ≤ t := by
    by_contra hh
    rcases (show t = 0 ∨ t = 1 by omega) with h|h <;> rw [h] at ht <;> simp at ht <;> omega
  have := Nat.mul_le_mul_left p hs
  omega

def D₀ (m n k : ℕ) := coef n m k * coef m n k

noncomputable def data (m n k p i j : ℕ) :=
  strip k (D₀ m n k) p (Z m n k) i j * rhs m n k i j (Z m n k i j)

noncomputable def edge (m k p i : ℕ) := J((p : ℤ) | rough k (m+i))

lemma signs_layer (m n : ℕ) (hd : p ∣ Nat.lcmUpto k) : Signs k (layer p (Z m n k)) :=
  fun _ hi _ hj => square ((unit m n hi hj).of_dvd_right hd).symm

lemma signs_rhs (m n : ℕ) (hk : 2 ≤ k) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    rhs m n k i j (Z m n k i j) ^ 2 = 1 := by
  have sx := spec k (show 0 < m+i by have := mem_Ioc.mp hi; omega)
  have sy := spec k (show 0 < n+j by have := mem_Ioc.mp hj; omega)
  have hz := odd_of_unit hk (unit m n hi hj)
  rw [rhs, mul_pow, mul_pow, mul_pow, qrSign.sq_eq_one (odd_of_unit hk sx.2.2)
    (odd_of_unit hk sy.2.2), qrSign.sq_eq_one hz hz, square (sx.2.1 _ sy.2.2).symm,
    square (sy.2.1 _ sx.2.2).symm, one_mul, one_mul, one_mul]

lemma solve {u v t : ℤ} (hv : v ^ 2 = 1) (ht : t ^ 2 = 1) (he : u * v = t) :
    v = u*t := by
  calc
    v = (u*v) * v * t := by rw [he, mul_right_comm, ← sq, ht, one_mul]
    _ = _ := by rw [mul_assoc u v v, ← sq, hv, mul_one]

theorem transformed (hk : 2 ≤ k) (hm : n < m) (hl : k ≤ 2 * p)
    (hd : p ∣ D₀ m n k) (he : lcmInterval m k = lcmInterval n k) :
    Same k (turn k p (layer p (Z m n k))) (data m n k p) := by
  have hx := signs_layer m n (hd.trans (coefficient hk hm))
  intro i hi j hj
  have ht := identity hk hm he hi hj
  rw [← D₀, decompose hl hd hi hj (hx i hi j hj)] at ht
  exact solve (preserves p hx i hi j hj) (signs_rhs m n hk hi hj) ht

theorem whole (hk : 2 ≤ k) (hm : n < m) (hl : k ≤ 2 * p)
    (hd : p ∣ D₀ m n k) (he : lcmInterval m k = lcmInterval n k) :
    Same k (layer p (Z m n k)) (turn k p (data m n k p)) :=
  recover hl (signs_layer m n (hd.trans (coefficient hk hm))) (transformed hk hm hl hd he)

lemma margins (hk : 2 ≤ k) (he : lcmInterval m k = lcmInterval n k) (p : ℕ) :
    Margins k (layer p (Z m n k)) (edge m k p) (edge n k p) := by
  constructor
  · intro i hi
    rw [edge, row he hi, expand _ _ _ (fun _ hj => odd_of_unit hk (unit m n hi hj))]
    rfl
  intro j hj
  rw [edge, col he hj, expand _ _ _ (fun _ hi => odd_of_unit hk (unit m n hi hj))]
  rfl

theorem boundary (hk : 2 ≤ k) (hm : n < m) (hl : k ≤ 2 * p)
    (hd : p ∣ D₀ m n k) (he : lcmInterval m k = lcmInterval n k) :
    Margins k (data m n k p) (edge m k p ∘ mate k p) (edge n k p ∘ mate k p) := by
  have hx := signs_layer m n (hd.trans (coefficient hk hm))
  have hh := transformed hk hm hl hd he
  have hy : Signs k (data m n k p) := by
    intro i hi j hj
    rw [← hh i hi j hj, preserves p hx i hi j hj]
  exact (feasible hl hy _ _).mp ⟨_, hx, hh, margins hk he p⟩

end Erdos677.CrossRecover
