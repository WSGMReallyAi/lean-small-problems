module

public import LeanSmallProblems.Erdos677.RoughGrid
public import LeanSmallProblems.Erdos677.Literature
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# 一行、一列和交点的二次互反恒等式

先分开三对互素因子，再把交点计数两次引入的符号还原。
-/

@[expose] public section
namespace Erdos677.CrossSymbol
open Finset RoughGrid
open scoped NumberTheorySymbols
variable {z r c a b k i m : ℕ}

lemma odd_ne {u : ℕ} (h : Odd u) : u ≠ 0 := by obtain ⟨v, hv⟩ := h; omega

lemma square (h : a.Coprime b) : J((a : ℤ) | b) ^ 2 = 1 := by
  apply jacobiSym.sq_one
  simpa [Int.gcd, Nat.Coprime] using h

lemma swap (ha : Odd a) (hb : Odd b) (h : a.Coprime b) :
    J((a : ℤ) | b) * J((b : ℤ) | a) = qrSign a b := by
  rw [jacobiSym.quadratic_reciprocity' ha hb, qrSign.symm hb ha, mul_assoc, ← sq,
    square h.symm, mul_one]

theorem cross (a b : ℕ) (hz : Odd z) (hr : Odd r) (hc : Odd c)
    (hzr : z.Coprime r) (hzc : z.Coprime c) (hrc : r.Coprime c) :
    J((↑(a * (z*r)) : ℤ) | c) * J((↑(b * (z*c)) : ℤ) | r) *
      J((↑(a*r*b*c) : ℤ) | z) =
    qrSign (z*r) (z*c) * qrSign z z * J((a : ℤ) | z*c) * J((b : ℤ) | z*r) := by
  let _ : NeZero z := ⟨odd_ne hz⟩
  let _ : NeZero r := ⟨odd_ne hr⟩
  let _ : NeZero c := ⟨odd_ne hc⟩
  simp only [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_right, qrSign.mul_left,
    qrSign.mul_right]
  rw [qrSign.symm hr hz]
  calc
    _ = (J((z : ℤ) | c) * J((c : ℤ) | z)) * (J((z : ℤ) | r) * J((r : ℤ) | z)) *
        (J((r : ℤ) | c) * J((c : ℤ) | r)) *
        (J((a : ℤ) | z) * J((a : ℤ) | c)) * (J((b : ℤ) | z) * J((b : ℤ) | r)) := by
          ac_rfl
    _ = _ := by
      rw [swap hz hc hzc, swap hz hr hzr, swap hr hc hrc]
      conv_lhs => rw [← one_mul (qrSign z c), ← qrSign.sq_eq_one hz hz, sq]
      ac_rfl

lemma offset (m : ℕ) {h : ℕ} (hd : z ∣ m + h) :
    J((↑(m+i) : ℤ) | z) = J((i : ℤ) - h | z) := by
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  rw [show (i : ℤ) - h - ↑(m+i) = - ↑(m + h) by push_cast; ring]
  exact dvd_neg.mpr (by exact_mod_cast hd)

lemma expand (s : Finset ℕ) (f : ℕ → ℕ) (t : ℤ) (ho : ∀ h ∈ s, Odd (f h)) :
    J(t | ∏ h ∈ s, f h) = ∏ h ∈ s, J(t | f h) := by
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | @insert h s hh ih =>
    have ht : ∀ l ∈ s, Odd (f l) := fun l hl => ho l (mem_insert_of_mem hl)
    rw [prod_insert hh, prod_insert hh, jacobiSym.mul_right' _ (odd_ne (ho h (mem_insert_self ..)))
      (prod_ne_zero_iff.mpr fun l hl => odd_ne (ht l hl)), ih ht]

def rest (k i : ℕ) := (Ioc 0 k).erase i

lemma arm (f : ℕ → ℕ) (ho : ∀ h ∈ rest k i, Odd (f h))
    (hd : ∀ h ∈ rest k i, f h ∣ m + h) :
    J((↑(m+i) : ℤ) | ∏ h ∈ rest k i, f h) = ∏ h ∈ rest k i, J((i : ℤ) - h | f h) := by
  rw [expand _ _ _ ho]
  exact prod_congr rfl fun h hh => offset m (hd h hh)

end Erdos677.CrossSymbol
