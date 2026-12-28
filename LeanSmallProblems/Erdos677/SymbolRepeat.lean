module

public import LeanSmallProblems.Erdos677.SymbolTrace

/-!
# 在任意预定精度下重复整张真实表的符号检验

保留左右两端各自的值，不假定原起点通过检验，更不假定存在反例。
-/

@[expose] public section
namespace Erdos677.SymbolRepeat
open Finset Period Packets RoughGrid SymbolMargins CrossMatrix CrossRecover
  SymbolRay SymbolTrace
open scoped NumberTheorySymbols
variable {k m n m' n' i j M Q s t T : ℕ}

def modulus (m n k Q : ℕ) := Q * Nat.lcmUpto k * (4 * (prodI m k * prodI n k))

lemma positive_mod (m n k : ℕ) (hq : 0 < Q) : 0 < modulus m n k Q := by
  have hh (x : ℕ) : 0 < prodI x k := by
    rw [← Literature.consecutive]
    exact prod_pos fun i hi => by have := mem_Ioc.mp hi; omega
  exact Nat.mul_pos (Nat.mul_pos hq (Nat.lcmUpto_pos _))
    (Nat.mul_pos (by decide) (Nat.mul_pos (hh m) (hh n)))

lemma into (m n k Q : ℕ) : Nat.lcmUpto k ∣ modulus m n k Q :=
  (dvd_mul_left _ _).trans (dvd_mul_right _ _)

lemma small_dvd (m : ℕ) (hi : i ∈ Ioc 0 k) : a m k i ∣ prodI m k :=
  (dvd_mul_right _ _).trans ((entry m hi).1.symm.dvd.trans
    ((dvd_mul_right _ _).trans (CrossCenter.remove m hi).symm.dvd))

lemma right (hk : 2 ≤ k) (hm : Trace m m' k M) (hn : Trace n n' k M)
    (hd : 4 * (prodI m k * prodI n k) ∣ M) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (z : ℕ) :
    rhs m' n' k i j z = rhs m n k i j z := by
  have h₁ : 4 * (a m k i : ℤ).natAbs ∣ M :=
    (Nat.mul_dvd_mul_left _ ((small_dvd m hi).trans (dvd_mul_right _ _))).trans hd
  have h₂ : 4 * (a n k j : ℤ).natAbs ∣ M :=
    (Nat.mul_dvd_mul_left _ ((small_dvd n hj).trans (dvd_mul_left _ _))).trans hd
  have hs := sign (oddR m' hk hi) (oddR m hk hi) (oddR n' hk hj) (oddR n hk hj)
    (hm.2 i hi).2 (hn.2 j hj).2 ((dvd_mul_right _ _).trans hd)
  have ha := mod_symbol (oddR n' hk hj) (oddR n hk hj) (hn.2 j hj).2 h₁
  have hb := mod_symbol (oddR m' hk hi) (oddR m hk hi) (hm.2 i hi).2 h₂
  have hm' := (hm.2 i hi).1
  have hn' := (hn.2 j hj).1
  unfold a at hm' hn' ha hb
  unfold R at hs ha hb
  rw [rhs, rhs, hm', hn', hs, ha, hb]

def Repeat (m n m' n' k Q : ℕ) :=
  Trace m m' k Q ∧ Trace n n' k Q ∧
  (∀ z ∈ grid k, cell m' n' z = cell m n z) ∧
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k,
    lhs k (D₀ m' n' k) (Z m' n' k) i j = lhs k (D₀ m n k) (Z m n k) i j ∧
    rhs m' n' k i j (Z m' n' k i j) = rhs m n k i j (Z m n k i j)

lemma shrink (hd : Q ∣ M) (h : Trace m m' k M) : Trace m m' k Q :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.of_dvd hd⟩⟩

theorem retain (hk : 2 ≤ k) (hd : period m n k s t (modulus m n k Q) ∣ T) :
    Repeat m n (m + s * T) (n + t * T) k Q := by
  obtain ⟨hm, hn⟩ := both (into m n k Q) hd
  have hq : Q ∣ modulus m n k Q := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  refine ⟨shrink hq hm, shrink hq hn, fun _ hz => same_cell hd hz, ?_⟩
  have hZ : ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, Z (m + s * T) (n + t * T) k i j = Z m n k i j := by
    intro i hi j hj
    rw [Z, same_packet hd (mem_product.mpr ⟨hi,hj⟩) k, Z]
  intro i hi j hj
  refine ⟨?_, by rw [hZ i hi j hj, right hk hm hn (dvd_mul_left _ _) hi hj]⟩
  unfold D₀ coef lhs
  rw [hm.1, hn.1, hZ i hi j hj]
  refine congrArg₂ (· * ·) (congrArg (_ * ·) ?_) ?_
  · refine prod_congr rfl fun h hh => ?_
    simp only [leg, hZ i hi j hj, hZ h (mem_erase.mp hh).2 j hj]
  refine prod_congr rfl fun h hh => ?_
  simp only [leg, hZ i hi j hj, hZ i hi h (mem_erase.mp hh).2]

theorem arbitrary (hk : 2 ≤ k) (hgap : n + k ≤ m) (hf : Free m n k s t)
    (hs : 0 < s) (ht : t ≤ s) (hq : 0 < Q) (N : ℕ) :
    ∃ T, N < T ∧ (n + t * T) + k ≤ m + s * T ∧
      Repeat m n (m + s * T) (n + t * T) k Q ∧
      lcmInterval (m + s * T) k ≠ lcmInterval (n + t * T) k := by
  let H := period m n k s t (modulus m n k Q)
  let B := Nat.lcmUpto k * Height.rows m n k 1
  let T := H * (N + B + 1)
  have hd : H ∣ T := dvd_mul_right _ _
  have hx : N + B + 1 ≤ T := Nat.le_mul_of_pos_left _ (positive hf (positive_mod m n k hq))
  have hu := Nat.mul_le_mul_right T ht
  exact ⟨T, by omega, by omega, retain hk hd, misses (by omega) hs hd (by unfold B at hx; omega)⟩

end Erdos677.SymbolRepeat
