module

public import LeanSmallProblems.Erdos677.CrossMatrix
public import LeanSmallProblems.Erdos677.SignTurn

/-!
# 在十字等式中同时摘出整张 p 符号表

行和列上的差只在绝对值等于 p 时需要替换。系数只拆出一个 p。
-/

@[expose] public section
namespace Erdos677.CrossStrip
open Finset CrossSymbol CrossMatrix SignTurn
open scoped NumberTheorySymbols
variable {k i j h p D : ℕ} {W : ℕ → ℕ → ℕ}

def layer (p : ℕ) (W : ℕ → ℕ → ℕ) (i j : ℕ) := J((p : ℤ) | W i j)

def reduced (p : ℕ) (f : ℕ → ℕ) (i h : ℕ) :=
  if ((i : ℤ) - h).natAbs = p then
    if i < h then J(-1 | f h) else J(-1 | f i)
  else leg f i h

def stripAxis (k p i : ℕ) (f : ℕ → ℕ) := ∏ h ∈ rest k i, reduced p f i h

def strip (k D p : ℕ) (W : ℕ → ℕ → ℕ) (i j : ℕ) :=
  J((↑(D / p) : ℤ) | W i j) * stripAxis k p i (fun h => W h j) * stripAxis k p j (W i)

lemma split_leg (hp : k ≤ 2 * p) (hi : i ∈ Ioc 0 k) (hh : h ∈ rest k i) (f : ℕ → ℕ) :
    leg f i h = reduced p f i h *
      (if h = mate k p i then J((p : ℤ) | f h) * J((p : ℤ) | f i) else 1) := by
  unfold reduced
  by_cases hd : ((i : ℤ) - h).natAbs = p
  · rw [ite_eq_left hd, ite_eq_left ((hit hp hi hh).mp hd), leg]
    split
    · rw [show (i : ℤ) - h = -1 * p by omega, show (h : ℤ) - i = p by omega,
        jacobiSym.mul_left, mul_assoc]
    rw [show (h : ℤ) - i = -1 * p by omega, show (i : ℤ) - h = p by omega,
      jacobiSym.mul_left, mul_left_comm]
  rw [ite_eq_right hd, ite_eq_right (mt (hit hp hi hh).mpr hd), mul_one]

lemma split_axis (hp : k ≤ 2 * p) (hi : i ∈ Ioc 0 k) (f : ℕ → ℕ)
    (hs : J((p : ℤ) | f i) ^ 2 = 1) :
    axis k i f = stripAxis k p i f * (J((p : ℤ) | f (mate k p i)) * J((p : ℤ) | f i)) := by
  unfold axis stripAxis
  rw [prod_congr rfl (fun h hh => split_leg hp hi hh f), prod_mul_distrib]
  congr 1
  rw [prod_eq_single (mate k p i)]
  · simp
  · intro h _ hn
    rw [ite_eq_right hn]
  intro hn
  have hm : mate k p i = i := by
    by_contra h
    exact hn (mem_erase.mpr ⟨h, inside hi p⟩)
  rw [hm, ite_eq_left rfl, ← sq, hs]

lemma joint (hp : k ≤ 2 * p) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hs : layer p W i j ^ 2 = 1) :
    axis k i (fun h => W h j) * axis k j (W i) =
      stripAxis k p i (fun h => W h j) * stripAxis k p j (W i) *
        (layer p W (mate k p i) j * layer p W i (mate k p j)) := by
  rw [split_axis hp hi (fun h => W h j) hs, split_axis hp hj (W i) hs]
  unfold layer at *
  calc
    _ = stripAxis k p i (fun h => W h j) * stripAxis k p j (W i) *
        (J((p : ℤ) | W (mate k p i) j) * J((p : ℤ) | W i (mate k p j))) *
        J((p : ℤ) | W i j)^2 := by rw [sq]; ring
    _ = _ := by rw [hs, mul_one]

theorem decompose (hp : k ≤ 2 * p) (hd : p ∣ D) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hs : layer p W i j ^ 2 = 1) :
    lhs k D W i j = strip k D p W i j * turn k p (layer p W) i j := by
  unfold lhs
  rw [mul_assoc, joint hp hi hj hs]
  conv_lhs => lhs; rw [← Nat.mul_div_cancel' hd, Nat.cast_mul, jacobiSym.mul_left]
  unfold strip turn layer
  ring

end Erdos677.CrossStrip
