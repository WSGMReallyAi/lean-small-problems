module

public import LeanSmallProblems.Erdos677.CrossRecover

/-!
# 只规定小素数上的行列读数

每一行在小素数支撑的分子上与真实行积有相同的雅可比符号。
不要求两者作为整数相等。横纵均相容时两个总乘积在这些分子上也相容。
-/

@[expose] public section
namespace Erdos677.SymbolMargins
open Finset RoughGrid CrossSymbol CrossMatrix
open scoped NumberTheorySymbols
variable {k m n i h z : ℕ} {W : ℕ → ℕ → ℕ}

noncomputable def R (m k i : ℕ) := rough k (m+i)
noncomputable def a (m k i : ℕ) := low k (m+i)
noncomputable def total (m k : ℕ) := ∏ i ∈ Ioc 0 k, R m k i
noncomputable def smallProd (m k : ℕ) := ∏ i ∈ Ioc 0 k, a m k i

def Units (k : ℕ) (W : ℕ → ℕ → ℕ) :=
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, (W i j).Coprime (Nat.lcmUpto k)

def Reads (m k : ℕ) (W : ℕ → ℕ → ℕ) :=
  ∀ i ∈ Ioc 0 k, ∀ t : ℤ, Small k t.natAbs →
    (∏ j ∈ Ioc 0 k, J(t | W i j)) = J(t | R m k i)

def Matches (m n k : ℕ) (W : ℕ → ℕ → ℕ) :=
  Units k W ∧ Reads m k W ∧ Reads n k (Function.swap W)

lemma flip (hw : Matches m n k W) : Matches n m k (Function.swap W) :=
  ⟨fun _ hi _ hj => hw.1 _ hj _ hi, hw.2.2, hw.2.1⟩

lemma entry (m : ℕ) (hi : i ∈ Ioc 0 k) :
    Split k (m+i) (a m k i) (R m k i) := spec k (by have := mem_Ioc.mp hi; omega)

lemma oddR (m : ℕ) (hk : 2 ≤ k) (hi : i ∈ Ioc 0 k) : Odd (R m k i) :=
  odd_of_unit hk (entry m hi).2.2

lemma diff (hi : i ∈ Ioc 0 k) (hh : h ∈ Ioc 0 k) (hne : i ≠ h) :
    Small k ((i : ℤ) - h).natAbs := by
  have := mem_Ioc.mp hi
  have := mem_Ioc.mp hh
  exact fun _ ht => ht.of_dvd_right (Cross.upto (by omega) (by omega))

lemma small_one (k : ℕ) : Small k (-1 : ℤ).natAbs := fun _ _ => Nat.coprime_one_right _

lemma read_total (hk : 2 ≤ k) (hw : Matches m n k W) {t : ℤ} (ht : Small k t.natAbs) :
    J(t | total m k) = J(t | total n k) := by
  unfold total
  rw [expand _ _ _ (fun _ hi => oddR m hk hi), expand _ _ _ (fun _ hi => oddR n hk hi)]
  calc
    _ = ∏ i ∈ Ioc 0 k, ∏ j ∈ Ioc 0 k, J(t | W i j) :=
      prod_congr rfl fun _ hi => (hw.2.1 _ hi _ ht).symm
    _ = _ := by
      rw [prod_comm]
      exact prod_congr rfl fun _ hj => hw.2.2 _ hj _ ht

lemma oddTotal (m : ℕ) (hk : 2 ≤ k) : Odd (total m k) :=
  odd_of_unit hk (Nat.Coprime.prod_left fun _ hi => (entry m hi).2.2)

lemma diagonal (hz : Odd z) : qrSign z z = J(-1 | z) := by
  rw [qrSign.neg_one_pow hz hz, jacobiSym.at_neg_one hz,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hz)]
  rcases Nat.even_or_odd (z / 2) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, ← two_mul r]
    simp only [pow_mul, neg_one_sq, one_pow]
  rw [hr]
  simp only [pow_mul, pow_add, pow_one, neg_one_sq, one_pow, one_mul]

lemma read_qr (hk : 2 ≤ k) (hw : Matches m n k W) (hz : Odd z) :
    qrSign z (total m k) = qrSign z (total n k) := by
  rw [qrSign.symm hz (oddTotal _ hk), qrSign.symm hz (oddTotal _ hk)]
  have ht := read_total hk hw (small_one k)
  rw [jacobiSym.at_neg_one (oddTotal _ hk), jacobiSym.at_neg_one (oddTotal _ hk)] at ht
  rw [qrSign, qrSign, ht]

lemma real (hk : 2 ≤ k) (he : lcmInterval m k = lcmInterval n k) : Matches m n k (Z m n k) := by
  refine ⟨fun _ hi _ hj => unit m n hi hj, ?_, ?_⟩
  · intro i hi t _
    rw [R, row he hi, expand _ _ _ (fun _ hj => odd_of_unit hk (unit m n hi hj))]
  intro j hj t _
  rw [R, col he hj, expand _ _ _ (fun _ hi => odd_of_unit hk (unit m n hi hj))]

end Erdos677.SymbolMargins
