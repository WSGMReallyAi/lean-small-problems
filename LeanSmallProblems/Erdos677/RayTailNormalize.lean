module

public import LeanSmallProblems.Erdos677.RayRecover

/-!
# 归一化乘积的前两项与贝祖根

从加权乘积的前两项中约去 Nδ。余项里额外保留的 D² 给出整个联合模数。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial

variable {k G p q A B J H N K V D : ℕ} {γ : ℤ}

/-- 已约去全部公共因子后，常数项与贝祖根匹配，线性项系数为单位。 -/
theorem tail_bezout (hn : 0 < N) (hd : D.Coprime K) (γ : ℤ) :
    let δ := K.gcd N
    let S := reducedMod N K * D ^ 2
    let R := pairRoot N K H D γ
    S.Coprime (K / δ) ∧ (S : ℤ) ∣ γ * ↑(H / δ : ℕ) - ↑(K / δ : ℕ) * R := by
  intro δ S R
  have hδ : 0 < δ := Nat.gcd_pos_of_pos_right _ hn
  have he : K.gcd (N * D ^ 2) = δ := by
    rw [Nat.gcd_comm, (hd.pow_left 2).gcd_mul_right_cancel, Nat.gcd_comm]
  have hk : δ * (K / δ) = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hs : δ * S = N * D ^ 2 := by
    rw [show S = N / δ * D ^ 2 from rfl, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hb : (1 : ℤ) = ↑(K / δ : ℕ) * K.gcdA (N * D ^ 2) +
      (S : ℤ) * K.gcdB (N * D ^ 2) := by
    apply mul_left_cancel₀ (show (δ : ℤ) ≠ 0 by positivity)
    rw [mul_one, mul_add, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
      hk, hs, ← Nat.gcd_eq_gcd_ab, he]
  have co : S.Coprime (K / δ) := by
    have hc : IsCoprime (↑(K / δ : ℕ) : ℤ) (S : ℤ) := by
      refine ⟨K.gcdA (N * D ^ 2), K.gcdB (N * D ^ 2), ?_⟩
      rw [mul_comm, mul_comm (K.gcdB _), ← hb]
    simpa only [Int.natAbs_natCast] using (Int.isCoprime_iff_nat_coprime.mp hc.symm)
  refine ⟨co, K.gcdB (N * D ^ 2) * γ * ↑(H / δ : ℕ), ?_⟩
  unfold R pairRoot
  change γ * ↑(H / δ : ℕ) - ↑(K / δ : ℕ) *
    (K.gcdA (N * D ^ 2) * ↑(H / δ : ℕ) * γ) = _
  linear_combination (γ * ↑(H / δ : ℕ)) * hb

/-- 只要求差、一次矩及共同尺度的数论关系，不要求真实碰撞。 -/
theorem tail_normalize (hn : 0 < N) (hk : V * J = N * K)
    (hv : N.Coprime V) (hu : D.Coprime V) (hd : D.Coprime K)
    (hh : K.gcd N ∣ H) (γ : ℤ) (j : ℕ) (W : ℤ[X]) :
    let Y := C (-(V : ℤ)) * X
    let S := reducedMod N K * D ^ 2
    let R := pairRoot N K H D γ
    ∃ Q : ℤ[X], linearTail Q S R ∧
      Y ^ j * (C (J : ℤ) * Y + C ((N : ℤ) * γ * H)) + C ((N : ℤ) ^ 2 * (D : ℤ) ^ 2) * W =
        C ((N : ℤ) * ↑(K.gcd N)) * Q := by
  intro Y S R
  let δ := K.gcd N
  let u := K / δ
  have hk₀ : δ * u = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hk₁ : (V : ℤ) * J = (N : ℤ) * (δ * (u : ℤ)) := by
    rw [← Nat.cast_mul δ u, hk₀, ← Nat.cast_mul, ← Nat.cast_mul, hk]
  have hs : (δ : ℤ) * S = (N : ℤ) * (D : ℤ) ^ 2 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul]
    change (↑(δ * (N / δ * D ^ 2) : ℕ) : ℤ) = _
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hc : S.Coprime V :=
    (hv.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))).mul_left (hu.pow_left 2)
  obtain ⟨hco,w,hw⟩ := tail_bezout (H := H) hn hd γ
  change γ * ↑(H / δ : ℕ) - (u : ℤ) * R = S * w at hw
  have hh' : (δ : ℤ) * ↑(H / δ : ℕ) = H := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hh]
  have h₁ : (J : ℤ) * (-V : ℤ) = N * (δ : ℤ) * (-u : ℤ) := by
    linear_combination -hk₁
  have h₂ : (N : ℤ) * γ * H = N * (δ : ℤ) * ((u : ℤ) * R + S * w) := by
    linear_combination ((N : ℤ) * δ) * hw - ((N : ℤ) * γ) * hh'
  have h₃ : (N : ℤ) ^ 2 * (D : ℤ) ^ 2 = N * (δ : ℤ) * S := by
    linear_combination -(N : ℤ) * hs
  let a := (-(V : ℤ)) ^ j * -(u : ℤ)
  let Z := Y ^ j * C w + W
  refine ⟨C a * X ^ j * (X - C R) + C (S : ℤ) * Z, ⟨a,j,Z,?_,rfl⟩,?_⟩
  · unfold a
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
      Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (hc.pow_right j).mul_right hco
  · unfold Z a Y
    rw [← mul_assoc (C (J : ℤ)), ← map_mul, h₁, h₂, h₃]
    simp only [map_mul, map_pow, map_add, map_neg, mul_pow]
    ring

end Erdos677.Ray
