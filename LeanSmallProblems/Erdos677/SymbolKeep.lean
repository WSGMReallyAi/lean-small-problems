module

public import LeanSmallProblems.Erdos677.SymbolInflate

/-!
# 放大公因数时保持完整的判据

这里要求格子高部模 4L_k 不变，行列边界再按给定 Q 保留。
-/

@[expose] public section
namespace Erdos677.SymbolKeep
open Finset Packets Period RoughGrid CrossSymbol CrossMatrix CrossRecover SymbolMargins
  SymbolTrace SymbolRepeat SymbolWitness SymbolInflate
open scoped NumberTheorySymbols
variable {k m n i j p M s t T Q : ℕ} {f g : ℕ → ℕ}

def close (k M : ℕ) (f g : ℕ → ℕ) :=
  ∀ h ∈ Ioc 0 k, Odd (f h) ∧ Odd (g h) ∧ f h ≡ g h [MOD M]

lemma axis_keep (hl : 4 * Nat.lcmUpto k ∣ M) (hi : i ∈ Ioc 0 k) (hc : close k M f g) :
    axis k i f = axis k i g := by
  refine prod_congr rfl fun h hh => ?_
  obtain ⟨hne, hh⟩ := mem_erase.mp hh
  have h₁ := mem_Ioc.mp hi
  have h₂ := mem_Ioc.mp hh
  have hx : ((i : ℤ) - h).natAbs ∣ Nat.lcmUpto k := Cross.upto (by omega) (by omega)
  have hy : ((h : ℤ) - i).natAbs ∣ Nat.lcmUpto k := Cross.upto (by omega) (by omega)
  obtain ⟨ha, hb, hu⟩ := hc h hh
  obtain ⟨ha', hb', hu'⟩ := hc i hi
  exact congrArg₂ (· * ·) (mod_symbol ha hb hu ((Nat.mul_dvd_mul_left 4 hx).trans hl))
    (mod_symbol ha' hb' hu' ((Nat.mul_dvd_mul_left 4 hy).trans hl))

def boost (m n k Q : ℕ) := 4 * modulus m n k Q

lemma bound (m n k Q : ℕ) : 4 * Nat.lcmUpto k ∣ boost m n k Q :=
  Nat.mul_dvd_mul_left _ (into m n k Q)

lemma basic (m n k Q : ℕ) : Nat.lcmUpto k ∣ boost m n k Q :=
  (dvd_mul_left _ 4).trans (bound ..)

theorem keep (hk : 2 ≤ k) (hm : n + k ≤ m) (h : Pass m n k p Q)
    (hd : stride m n k s t (boost m n k Q) ∣ T) :
    Pass (m + s * T) (n + t * T) k p Q := by
  have hL := basic m n k Q
  have h4 := bound m n k Q
  have hQ : Q ∣ boost m n k Q :=
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  have hP : 4 * (prodI m k * prodI n k) ∣ boost m n k Q :=
    (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hx := record hL ((Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)).trans (base hd)) s
  have hy := record hL ((Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)).trans (base hd)) t
  have ha : coef (n + t * T) (m + s * T) k = coef n m k := by rw [coef, hx.1, hy.1, coef]
  have hb : coef (m + s * T) (n + t * T) k = coef m n k := by rw [coef, hx.1, hy.1, coef]
  have hd₀ : D₀ (m + s * T) (n + t * T) k = D₀ m n k := by rw [D₀, ha, hb, D₀]
  have hc (i : ℕ) (hi : i ∈ Ioc 0 k) (j : ℕ) (hj : j ∈ Ioc 0 k) :=
    (more hL hd hi hj).2
  obtain ⟨hp, hl, hu, hB, hs, he, hr, hv, hw⟩ := h
  refine ⟨hp, hl, hu, hb.symm ▸ hB, by rwa [ha,hb], ?_, ?_, ?_, ?_⟩
  · have hsmall {b c : ℕ} (hh : Trace b c k (boost m n k Q)) : smallProd c k = smallProd b k :=
      prod_congr rfl fun _ hi => (hh.2 _ hi).1
    rwa [ha, hb, hsmall hx, hsmall hy]
  · intro i hi
    exact ((hx.2 i hi).2.of_dvd hQ).trans ((hr i hi).trans
      (Nat.ModEq.prod fun j hj => ((hc i hi j hj).of_dvd hQ).symm))
  · intro j hj
    exact ((hy.2 j hj).2.of_dvd hQ).trans ((hv j hj).trans
      (Nat.ModEq.prod fun i hi => ((hc i hi j hj).of_dvd hQ).symm))
  intro i hi j hj
  have ho (a b : ℕ) {u v : ℕ} (h₁ : u ∈ Ioc 0 k) (h₂ : v ∈ Ioc 0 k) :=
    odd_of_unit hk (unit a b h₁ h₂)
  have hz := ho (m + s * T) (n + t * T) hi hj
  have hz' := ho m n hi hj
  have hq := sign hz hz' hz hz' (hc i hi j hj) (hc i hi j hj)
    ((dvd_mul_right _ _).trans h4)
  have hh : D₀ m n k ∣ Nat.lcmUpto k := coefficient hk (by omega)
  have hd' : 4 * (D₀ m n k : ℤ).natAbs ∣ boost m n k Q :=
    (Nat.mul_dvd_mul_left 4 hh).trans h4
  have hcol : close k (boost m n k Q) (fun h => Z (m + s * T) (n + t * T) k h j)
      (fun h => Z m n k h j) :=
    fun h hh => ⟨ho _ _ hh hj, ho _ _ hh hj, hc h hh j hj⟩
  have hrow : close k (boost m n k Q) (Z (m + s * T) (n + t * T) k i) (Z m n k i) :=
    fun h hh => ⟨ho _ _ hi hh, ho _ _ hi hh, hc i hi h hh⟩
  rw [hd₀, right hk hx hy hP hi hj, lhs, mod_symbol hz hz' (hc i hi j hj) hd',
    axis_keep h4 hi hcol, axis_keep h4 hj hrow]
  exact (hw i hi j hj).trans (by unfold rhs; rw [hq])

end Erdos677.SymbolKeep
