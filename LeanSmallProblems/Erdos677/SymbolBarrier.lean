module

public import LeanSmallProblems.Erdos677.SymbolRepair

/-!
# 边界相容就足以补齐一个大素数层

本定理只解符号系统，不声称修改后的格子有给定的整数行列积。
-/

@[expose] public section
namespace Erdos677.SymbolBarrier
open Finset RoughGrid CrossSymbol CrossMatrix CrossCenter SymbolMargins SymbolBorder
  SignTurn CrossStrip CrossRecover SymbolRepair
open scoped NumberTheorySymbols
variable {k p i j m n A B D : ℕ} {W : ℕ → ℕ → ℕ}

noncomputable def target (m n k : ℕ) (W : ℕ → ℕ → ℕ) (i j : ℕ) :=
  rhs m n k i j (W i j)

lemma axis_sign {f : ℕ → ℕ} (hi : i ∈ Ioc 0 k)
    (hf : ∀ h ∈ Ioc 0 k, (f h).Coprime (Nat.lcmUpto k)) : axis k i f ^ 2 = 1 := by
  rw [axis, ← prod_pow]
  refine prod_eq_one fun h hh => ?_
  obtain ⟨hne, hh'⟩ := mem_erase.mp hh
  rw [leg, mul_pow, off hi hh (hf i hi), off hh' (mem_erase.mpr ⟨Ne.symm hne, hi⟩)
      (hf h hh'), one_mul]

lemma lhs_sign (hw : Units k W) (hd : D ∣ Nat.lcmUpto k) : Signs k (lhs k D W) := by
  intro i hi j hj
  rw [lhs, mul_pow, mul_pow, axis_sign hi (fun _ hh => hw _ hh _ hj), axis_sign hj (hw i hi),
    square ((hw _ hi _ hj).of_dvd_right hd).symm, one_mul, one_mul]

lemma target_sign (m n : ℕ) (hk : 2 ≤ k) (hw : Units k W) : Signs k (target m n k W) := by
  intro i hi j hj
  have sx := entry m hi
  have sy := entry n hj
  have hz := odd_of_unit hk (hw _ hi _ hj)
  unfold R a at sx sy
  rw [target, rhs, mul_pow, mul_pow, mul_pow, qrSign.sq_eq_one (odd_of_unit hk sx.2.2)
    (odd_of_unit hk sy.2.2), qrSign.sq_eq_one hz hz, square (sx.2.1 _ sy.2.2).symm,
    square (sy.2.1 _ sx.2.2).symm, one_mul, one_mul, one_mul]

theorem completion (hk : 2 ≤ k) (hp : k ≤ 2 * p)
    (hd : A * B ∣ Nat.lcmUpto k) (hpd : p ∣ A * B)
    (hb : A * smallProd m k = B * smallProd n k) (hw : Matches m n k W) :
    let X := layer p W
    let S := strip k (A * B) p W
    let T := target m n k W
    Repairs k p X S T (turn k p (S * T)) ∧
      ∀ Y, Repairs k p X S T Y → Same k Y (turn k p (S * T)) := by
  have hx : Signs k (layer p W) := fun _ hi _ hj =>
    square ((hw.1 _ hi _ hj).of_dvd_right (hpd.trans hd)).symm
  have hl := lhs_sign hw.1 hd
  have he : Same k (lhs k (A * B) W) (strip k (A * B) p W * turn k p (layer p W)) :=
    fun _ hi _ hj => decompose hp hpd hi hj (hx _ hi _ hj)
  exact ⟨repair hp hx hl (target_sign m n hk hw.1) he (both hk hw hd hb),
    fun _ hy => SymbolRepair.unique hp (vanish (preserves p hx) hl he) hy⟩

lemma factor (m k : ℕ) : prodI m k = smallProd m k * total m k := by
  rw [← Literature.consecutive, smallProd, total, ← prod_mul_distrib]
  exact prod_congr rfl fun _ hi => (entry m hi).1

lemma real_rough (he : lcmInterval m k = lcmInterval n k) : total m k = total n k := by
  unfold total R
  rw [prod_congr rfl (fun _ hi => row he hi), prod_congr (f := fun j => rough k (n+j)) rfl
    (fun _ hj => col he hj), prod_comm]

theorem small_balance (hk : 2 ≤ k) (he : lcmInterval m k = lcmInterval n k) :
    Period.coef n m k * smallProd m k = Period.coef m n k * smallProd n k := by
  have ht := (Period.exact_ratio m n k).mp he
  rw [factor, factor, real_rough he] at ht
  apply Nat.eq_of_mul_eq_mul_right (show 0 < total n k from Nat.pos_of_ne_zero
    (odd_ne (oddTotal n hk)))
  convert ht using 1 <;> ac_rfl

theorem criterion (hk : 2 ≤ k) :
    lcmInterval m k = lcmInterval n k ↔
    Period.coef n m k * smallProd m k = Period.coef m n k * smallProd n k ∧
      total m k = total n k := by
  refine ⟨fun he => ⟨small_balance hk he, real_rough he⟩, ?_⟩
  rintro ⟨hs, ht⟩
  apply (Period.exact_ratio m n k).mpr
  rw [factor, factor, ht]
  linear_combination total n k * hs

end Erdos677.SymbolBarrier
