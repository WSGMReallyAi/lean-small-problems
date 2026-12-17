module
public import LeanSmallProblems.RingPatterns.Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RingPatterns

variable {T : Type} [CommRing T]

structure RegularPair (T : Type) [CommRing T] : Prop where
  two : ∀ a : T, 2 * a = 0 → a = 0
  pair : ∃ x y : T, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0

namespace Cert

private def sign (x : T) : Fin 3 → T := ![0, x, -x]
private def fst : Fin 9 → Fin 3 := ![0,0,1,2,1,1,2,2,0]
private def snd : Fin 9 → Fin 3 := ![1,2,0,0,1,2,1,2,0]
private def grid (x y : T) (i : Fin 9) := sign x (fst i) + sign y (snd i)

private theorem sign_inj (h : RegularPair T) {x : T} (hx : x ≠ 0) :
    Function.Injective (sign x) := by
  have ne : x ≠ -x := by
    intro e
    apply hx
    apply h.two
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp e.symm
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sign, hx, ne, Ne.symm hx, Ne.symm ne]

private theorem smul_sign (x t : T) (i : Fin 3) : t * sign x i = sign (t*x) i := by
  fin_cases i <;> simp [sign]

private theorem grid_inj (h : RegularPair T) {x y t : T}
    (hx : t * x ≠ 0) (hy : y ≠ 0) (e : t * y = 0) : Function.Injective (grid x y) := by
  intro i j hij
  have f := congrArg (t * ·) hij
  have zero (k : Fin 3) : sign (0 : T) k = 0 := by fin_cases k <;> simp [sign]
  simp only [grid, mul_add, smul_sign, e, zero, add_zero] at f
  have a := sign_inj h hx f
  unfold grid at hij
  rw [a] at hij
  have b := sign_inj h hy (add_left_cancel hij)
  have both : ∀ i j : Fin 9, fst i = fst j → snd i = snd j → i = j := by decide +kernel
  exact both i j a b

def Models (T : Type) [CommRing T] (m : Fin 9 → Fin 9 → ℕ) : Prop :=
  ∃ r s : Fin 9 → T, Function.Injective r ∧ Function.Injective s ∧
    ∀ i j, m i j < 9 → r i * r j = s ⟨m i j % 9, Nat.mod_lt _ (by decide)⟩

private def out (n : ℕ) : Fin 9 := ⟨n % 9, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
-- 逐格化简九阶乘法表。
private theorem nil_mul {t : T} (e : t * t = 0) (i j : Fin 9) (h : tableNil i j < 9) :
    grid 1 t i * grid 1 t j = grid 1 t (out (tableNil i j)) := by
  have e2 : t^2 = 0 := by rw [pow_two, e]
  fin_cases i <;> fin_cases j <;>
    simp [grid, sign, fst, snd, out, tableNil, mul_add, add_mul, e] at * <;> ring

set_option maxHeartbeats 2000000 in
-- 逐格化简九阶乘法表。
private theorem split_mul {x y : T} (e : x * y = 0) (i j : Fin 9) :
    grid x y i * grid x y j = grid (x*x) (y*y) (out (tableSplit i j)) := by
  have f : y*x = 0 := by rw [mul_comm, e]
  fin_cases i <;> fin_cases j <;>
    simp [grid, sign, fst, snd, out, tableSplit, mul_add, add_mul, e, f]

theorem models (h : RegularPair T) : Models T tableNil ∨ Models T tableSplit := by
  by_cases hn : SquareZero T
  · obtain ⟨t,ht,e⟩ := hn
    have inj := grid_inj h (x := 1) (by simpa using ht : t*1 ≠ 0) ht e
    exact Or.inl ⟨_,_,inj,inj,nil_mul e⟩
  · obtain ⟨x,y,hx,hy,e⟩ := h.pair
    have sq {a : T} (ha : a ≠ 0) : a*a ≠ 0 := fun he => hn ⟨a,ha,he⟩
    have inj := grid_inj h (sq hx) hy e
    have inj' := grid_inj h (sq (sq hx)) (sq hy) (by
      rw [show x*x*(y*y) = x*y*(x*y) by ring, e, zero_mul])
    exact Or.inr ⟨_,_,inj,inj',fun i j _ => split_mul e i j⟩

end Cert
end RingPatterns
