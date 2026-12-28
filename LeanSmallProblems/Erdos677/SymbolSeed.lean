module

public import LeanSmallProblems.Erdos677.SymbolBarrier

/-!
# 初始符号表何时存在

第一行、第一列和角上的一次构造给出精确判据。
构造只实现指定读数，未对初始表格子的互素性和实际大小作要求。
-/

@[expose] public section
namespace Erdos677.SymbolSeed
open Finset RoughGrid CrossSymbol CrossMatrix SymbolMargins SymbolBorder SymbolBarrier
open scoped NumberTheorySymbols
variable {m n k i j : ℕ}

def Agrees (m n k : ℕ) :=
  ∀ t : ℤ, Small k t.natAbs → J(t | total m k) = J(t | total n k)

noncomputable def seed (m n k i j : ℕ) :=
  if i = 1 then
    if j = 1 then R m k 1 * remR n k 1 else R n k j
  else if j = 1 then R m k i else 1

lemma rem_unit (m : ℕ) (_hi : i ∈ Ioc 0 k) :
    (remR m k i).Coprime (Nat.lcmUpto k) :=
  Nat.Coprime.prod_left fun _ hh => (entry m (mem_erase.mp hh).2).2.2

lemma start (hk : 2 ≤ k) : 1 ∈ Ioc 0 k := mem_Ioc.mpr (by omega)

lemma units (m n : ℕ) (hk : 2 ≤ k) : Units k (seed m n k) := by
  intro i hi j hj
  unfold seed
  split_ifs
  · exact (entry m (start hk)).2.2.mul_left (rem_unit n (start hk))
  · exact (entry n hj).2.2
  · exact (entry m hi).2.2
  exact Nat.coprime_one_left _

lemma row_one (m n : ℕ) (hk : 2 ≤ k) :
    (∏ j ∈ Ioc 0 k, seed m n k 1 j) = (R m k 1 * remR n k 1) * remR n k 1 := by
  rw [← mul_prod_erase _ _ (start hk)]
  refine congrArg₂ (· * ·) (by simp [seed]) (prod_congr rfl fun j hj => ?_)
  simp [seed, (mem_erase.mp hj).1]

lemma col_one (m n : ℕ) (hk : 2 ≤ k) :
    (∏ i ∈ Ioc 0 k, seed m n k i 1) = total m k * remR n k 1 := by
  have ha : (∏ i ∈ rest k 1, seed m n k i 1) = remR m k 1 :=
    prod_congr rfl fun i hi => by simp [seed, (mem_erase.mp hi).1]
  have ht : R m k 1 * remR m k 1 = total m k := mul_prod_erase _ _ (start hk)
  rw [← mul_prod_erase _ _ (start hk), ← ht]
  unfold rest at ha
  rw [ha, mul_right_comm]
  simp [seed]

lemma rows_off (n : ℕ) (hk : 2 ≤ k) (hi : i ≠ 1) :
    (∏ j ∈ Ioc 0 k, seed m n k i j) = R m k i := by
  rw [prod_eq_single_of_mem 1 (start hk)]
  · simp [seed, hi]
  intro j _ hj
  simp [seed, hi, hj]

lemma cols_off (m : ℕ) (hk : 2 ≤ k) (hj : j ≠ 1) :
    (∏ i ∈ Ioc 0 k, seed m n k i j) = R n k j := by
  rw [prod_eq_single_of_mem 1 (start hk)]
  · simp [seed, hj]
  intro i _ hi
  simp [seed, hi, hj]

lemma duplicate {r u : ℕ} (hk : 2 ≤ k) (hr : Odd r)
    (hu : u.Coprime (Nat.lcmUpto k)) {t : ℤ} (ht : Small k t.natAbs) :
    J(t | r * u * u) = J(t | r) := by
  have hd := odd_ne (odd_of_unit hk hu)
  have hs : t.gcd u = 1 := by simpa [Int.gcd, Nat.Coprime] using (ht u hu).symm
  rw [mul_assoc, jacobiSym.mul_right' _ (odd_ne hr) (mul_ne_zero hd hd),
    jacobiSym.mul_right' _ hd hd, ← sq, jacobiSym.sq_one hs, mul_one]

theorem construct (hk : 2 ≤ k) (he : Agrees m n k) : Matches m n k (seed m n k) := by
  refine ⟨units m n hk, ?_, ?_⟩
  · intro i hi t ht
    rw [← expand _ _ _ (fun _ hj => odd_of_unit hk (units m n hk _ hi _ hj))]
    by_cases hh : i = 1
    · subst i
      rw [row_one m n hk, duplicate hk (oddR m hk hi) (rem_unit n hi) ht]
    rw [rows_off n hk hh]
  intro j hj t ht
  unfold Function.swap
  rw [← expand _ _ _ (fun _ hi => odd_of_unit hk (units m n hk _ hi _ hj))]
  by_cases hh : j = 1
  · subst j
    have hn := odd_ne (odd_of_unit hk (rem_unit n hj))
    have ht' : R n k 1 * remR n k 1 = total n k := mul_prod_erase _ _ hj
    rw [col_one m n hk, jacobiSym.mul_right' _ (odd_ne (oddTotal m hk)) hn, he t ht,
      ← jacobiSym.mul_right' _ (odd_ne (oddTotal n hk)) hn, ← ht',
      duplicate hk (oddR n hk hj) (rem_unit n hj) ht]
  rw [cols_off m hk hh]

theorem iff_agrees (hk : 2 ≤ k) :
    (∃ W, Matches m n k W) ↔ Agrees m n k :=
  ⟨fun ⟨_, hw⟩ _ ht => read_total hk hw ht, fun he => ⟨_, construct hk he⟩⟩

end Erdos677.SymbolSeed
