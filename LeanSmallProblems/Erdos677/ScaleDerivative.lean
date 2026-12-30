module

public import LeanSmallProblems.Erdos677.ScaleContent
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# 缩放后导数的本原性与精确幂整除

每个素数处的约化次数若在 1 到 p−1 之间，则导数的最高项在该处不消失。
经本原化后，来自这个导数的幂因子仍然完整保留。
-/

@[expose] public section
namespace Erdos677.ScaleDerivative
open Polynomial ScaleContent

/-- 在素数域上，最高次不是特征的倍数就足以保证形式导数非零。 -/
theorem derivative_nonzero {p : ℕ} (hp : p.Prime) {V : (ZMod p)[X]}
    (hd : ¬ p ∣ V.natDegree) : V.derivative ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < V.natDegree :=
    Nat.pos_of_ne_zero fun he => hd (he.symm ▸ dvd_zero p)
  have hlead := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)
  have hcast : (V.natDegree : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  intro h
  have hz := coeff_derivative V (V.natDegree - 1)
  rw [h, coeff_zero, ← Nat.cast_add_one, Nat.sub_add_cancel hpos, ← leadingCoeff] at hz
  exact (mul_ne_zero hlead hcast) hz.symm

/-- 各约化次数均为正且小于特征时，整数导数为本原多项式。 -/
theorem derivative_primitive {U : ℤ[X]} (hu : NonconstantMod U)
    (hd : ∀ p : ℕ, p.Prime → (U.map (Int.castRingHom (ZMod p))).natDegree < p) :
    U.derivative.IsPrimitive := by
  rw [primitive_iff]
  intro p hp
  rw [← derivative_map]
  exact derivative_nonzero hp (fun h => (hd p hp).not_ge (Nat.le_of_dvd (hu p hp) h))

/-- 原始代换中出现导数的任意幂时，归一化取值仍有同一幂的精确分解。 -/
theorem derivative_factor_eval {U G Q : ℤ[X]} {e : ℕ} (hu : NonconstantMod U)
    (hd : ∀ p : ℕ, p.Prime → (U.map (Int.castRingHom (ZMod p))).natDegree < p)
    (h0 : U.eval 0 = 1) (hg : G ≠ 0) (hf : G.comp U = U.derivative ^ e * Q) :
    G.primPart.eval 1 = U.derivative.eval 0 ^ e * Q.primPart.eval 0 := by
  rw [factor_eval hu h0 hg hf, (derivative_primitive hu hd).primPart_eq]

/-- 特别地，导数平方整除本原部分在 1 处的取值。 -/
theorem derivative_square_dvd {U G Q : ℤ[X]} (hu : NonconstantMod U)
    (hd : ∀ p : ℕ, p.Prime → (U.map (Int.castRingHom (ZMod p))).natDegree < p)
    (h0 : U.eval 0 = 1) (hg : G ≠ 0) (hf : G.comp U = U.derivative ^ 2 * Q) :
    U.derivative.eval 0 ^ 2 ∣ G.primPart.eval 1 :=
  ⟨Q.primPart.eval 0, derivative_factor_eval hu hd h0 hg hf⟩

end Erdos677.ScaleDerivative
