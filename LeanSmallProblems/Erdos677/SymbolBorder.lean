module

public import LeanSmallProblems.Erdos677.SymbolCollapse

/-!
# 单行边界已由小素数的总积等式决定

用本行作交点，同行以外的全部大素数部分作另一条臂。完全不引用区间碰撞。
-/

@[expose] public section
namespace Erdos677.SymbolBorder
open Finset RoughGrid CrossSymbol CrossMatrix CrossCenter SymbolMargins SymbolCollapse
open scoped NumberTheorySymbols
variable {k m n i A B z : ℕ} {W : ℕ → ℕ → ℕ}

noncomputable def remR (m k i : ℕ) := ∏ h ∈ rest k i, R m k h
noncomputable def remA (m k i : ℕ) := ∏ h ∈ rest k i, a m k h

lemma tail (m : ℕ) (_hi : i ∈ Ioc 0 k) :
    tailProd m k i = remA m k i * remR m k i := by
  rw [remA, remR, ← prod_mul_distrib]
  exact prod_congr rfl fun _ hh => (entry m (mem_erase.mp hh).2).1

lemma member (m : ℕ) (hi : i ∈ Ioc 0 k) : R m k i ∣ m + i :=
  (dvd_mul_left _ _).trans (entry m hi).1.symm.dvd

lemma coprime (m : ℕ) (hk : 2 ≤ k) (hi : i ∈ Ioc 0 k) :
    (R m k i).Coprime (remR m k i) := by
  have h := delta_sq hi (entry m hi).2.2
  rw [← tail_eq k (member m hi)] at h
  have hc : (tailProd m k i).Coprime (R m k i) := by
    by_contra hn
    have hg : (↑(tailProd m k i) : ℤ).gcd (R m k i) ≠ 1 := by
      simpa [Int.gcd, Nat.Coprime] using hn
    rw [jacobiSym.eq_zero_iff.mpr ⟨odd_ne (oddR m hk hi), hg⟩] at h
    simp at h
  exact hc.symm.of_dvd_right ((dvd_mul_left _ _).trans (tail m hi).symm.dvd)

lemma substitute (hi : i ∈ Ioc 0 k) (hd : A * B ∣ Nat.lcmUpto k)
    (hb : A * smallProd m k = B * smallProd n k) :
    J((↑(a m k i * 1 * smallProd n k * remR m k i) : ℤ) | R m k i) =
      J((↑(A * B) : ℤ) | R m k i) * delta k i (R m k i) := by
  have h : a m k i * remA m k i = smallProd m k := mul_prod_erase _ _ hi
  have eq : B^2 * (a m k i * 1 * smallProd n k * remR m k i) =
      a m k i ^ 2 * (A * B * tailProd m k i) := by
    rw [tail m hi]
    calc
      _ = B * a m k i * (B * smallProd n k) * remR m k i := by ring
      _ = _ := by rw [← hb, ← h]; ring
  have hs {u : ℕ} (hu : u.Coprime (R m k i)) (t : ℕ) :
      J((↑(u^2 * t) : ℤ) | R m k i) = J((t : ℤ) | R m k i) := by
    rw [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.sq_one' (by
      simpa [Int.gcd, Nat.Coprime] using hu), one_mul]
  have hu := (entry m hi).2.2
  have hB := (hu.of_dvd_right ((dvd_mul_left _ _).trans hd)).symm
  rw [← hs hB, eq, hs ((entry m hi).2.1 _ hu).symm, Nat.cast_mul, jacobiSym.mul_left,
    tail_eq k (member m hi)]

theorem balanced (hk : 2 ≤ k) (hi : i ∈ Ioc 0 k) (hw : Matches m n k W)
    (hd : A * B ∣ Nat.lcmUpto k) (hb : A * smallProd m k = B * smallProd n k) :
    (∏ j ∈ Ioc 0 k, lhs k (A * B) W i j) =
    ∏ j ∈ Ioc 0 k, rhs m n k i j (W i j) := by
  have hc : Odd (remR m k i) :=
    odd_prod hk (fun _ hh => (entry m (mem_erase.mp hh).2).2.2)
  have hv := cross (a m k i) (smallProd n k) (oddR m hk hi) (show Odd 1 by exact odd_one)
    hc (Nat.coprime_one_right _) (coprime m hk hi) (Nat.coprime_one_left _)
  have ht : R m k i * remR m k i = total m k := mul_prod_erase _ _ hi
  rw [substitute hi hd hb, jacobiSym.one_right, mul_one, mul_one, ht, ← (entry m hi).1] at hv
  rw [horizontal hw hd hi, other hk hw hi, ← hv,
    axis_eq (m := m) _ (fun _ hh => oddR m hk (mem_erase.mp hh).2)
      (fun _ hh => member m (mem_erase.mp hh).2)]
  unfold remR
  ac_rfl

theorem both (hk : 2 ≤ k) (hw : Matches m n k W)
    (hd : A * B ∣ Nat.lcmUpto k) (hb : A * smallProd m k = B * smallProd n k) :
    SignTurn.Margins k (lhs k (A * B) W)
      (SignTurn.rows k (fun i j => rhs m n k i j (W i j)))
      (SignTurn.cols k (fun i j => rhs m n k i j (W i j))) := by
  refine ⟨fun _ hi => balanced hk hi hw hd hb, ?_⟩
  intro j hj
  have hv := balanced hk hj (flip hw) (A := B) (B := A) (by rwa [mul_comm]) hb.symm
  rw [mul_comm B A] at hv
  refine (prod_congr rfl ?_).trans (hv.trans (prod_congr rfl ?_))
  · intro i _
    simp only [lhs, Function.swap]
    rw [mul_right_comm]
  intro i hi
  change rhs n m k j i (W i j) = rhs m n k i j (W i j)
  unfold rhs
  have hq := qrSign.symm (oddR n hk hj) (oddR m hk hi)
  unfold R at hq
  rw [hq, mul_right_comm]

end Erdos677.SymbolBorder
