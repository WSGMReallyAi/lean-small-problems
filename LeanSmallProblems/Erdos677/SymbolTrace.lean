module

public import LeanSmallProblems.Erdos677.SymbolRay

/-!
# 平移保持低部、周期系数和任意预定精度的高部

先逐项处理。这里的精度可以随给定的起点和长度任意选取。
-/

@[expose] public section
namespace Erdos677.SymbolTrace
open Finset Period RoughGrid SymbolMargins SymbolRay
open scoped NumberTheorySymbols
variable {k m n i M s t T x y : ℕ}

lemma add (m : ℕ) (hd : M ∣ x) : m + x ≡ m [MOD M] := by
  simpa only [add_zero] using hd.modEq_zero_nat.add_left m

lemma split_shift (hM : Nat.lcmUpto k ∣ M) (hx : 0 < x) (hd : M * x ∣ y) :
    low k (x+y) = low k x ∧ rough k (x+y) ≡ rough k x [MOD M] := by
  obtain ⟨v, hv⟩ := hd
  let r := rough k x + M * (rough k x * v)
  have hr : r ≡ rough k x [MOD M] := add _ (dvd_mul_right _ _)
  have hc : r.Coprime (Nat.lcmUpto k) := (hr.of_dvd hM).gcd_eq.trans (spec k hx).2.2
  have hs : Split k (x+y) (low k x) r := by
    refine ⟨?_, (spec k hx).2.1, hc⟩
    rw [hv]
    calc
      _ = low k x * rough k x + M * (low k x * rough k x) * v := by rw [← (spec k hx).1]
      _ = _ := by unfold r; ring
  have hxy : 0 < x + y := by omega
  have he := RoughGrid.unique (spec k hxy) hs
  have hu := (spec k hxy).1
  rw [he] at hu
  have hp : 0 < r := Nat.pos_of_mul_pos_left (hu ▸ hxy : 0 < low k (x+y) * r)
  exact ⟨Nat.eq_of_mul_eq_mul_right hp (hu.symm.trans hs.1), he.symm ▸ hr⟩

def Trace (m m' k M : ℕ) :=
  loss m' k = loss m k ∧ ∀ i ∈ Ioc 0 k, a m' k i = a m k i ∧ R m' k i ≡ R m k i [MOD M]

theorem record (hM : Nat.lcmUpto k ∣ M) (hd : M * prodI m k ∣ T) (s : ℕ) :
    Trace m (m + s * T) k M := by
  have hu := ((Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)).trans hM).trans
    ((dvd_mul_right _ _).trans hd)
  refine ⟨periodic (add _ (dvd_mul_of_dvd_right hu _)), ?_⟩
  intro i hi
  have hh : m + i ∣ prodI m k := (dvd_mul_right _ _).trans (CrossCenter.remove m hi).symm.dvd
  unfold a R
  rw [add_right_comm m]
  exact split_shift hM (by have := mem_Ioc.mp hi; omega)
    (dvd_mul_of_dvd_right ((Nat.mul_dvd_mul_left M hh).trans hd) s)

theorem both (hM : Nat.lcmUpto k ∣ M) (hd : period m n k s t M ∣ T) :
    Trace m (m + s * T) k M ∧ Trace n (n + t * T) k M :=
  ⟨record hM ((Nat.mul_dvd_mul_left M (dvd_mul_right _ _)).trans (step hd)) s,
   record hM ((Nat.mul_dvd_mul_left M (dvd_mul_left _ _)).trans (step hd)) t⟩

lemma mod_symbol {a : ℤ} (hx : Odd x) (hy : Odd y) (hm : x ≡ y [MOD M])
    (hd : 4 * a.natAbs ∣ M) : J(a | x) = J(a | y) := by
  rw [jacobiSym.mod_right a hx, jacobiSym.mod_right a hy, show x % (4*a.natAbs) =
    y % (4*a.natAbs) from hm.of_dvd hd]

lemma first {z : ℕ} (hx : Odd x) (hy : Odd y) (hm : x ≡ y [MOD M]) (hd : 4 ∣ M) :
    qrSign x z = qrSign y z := by
  have he := mod_symbol (a := -1) hx hy hm (by simpa using hd)
  rw [jacobiSym.at_neg_one hx, jacobiSym.at_neg_one hy] at he
  rw [qrSign, qrSign, he]

lemma sign {u v : ℕ} (hx : Odd x) (hy : Odd y) (hu : Odd u) (hv : Odd v)
    (hm : x ≡ y [MOD M]) (hn : u ≡ v [MOD M]) (hd : 4 ∣ M) :
    qrSign x u = qrSign y v := by
  rw [first hx hy hm hd, qrSign.symm hy hu, first hu hv hn hd, qrSign.symm hv hy]

end Erdos677.SymbolTrace
