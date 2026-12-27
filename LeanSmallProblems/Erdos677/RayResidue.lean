module

public import LeanSmallProblems.Erdos677.RayComplement

/-!
# 互补平方的剩余类方程

用贝祖等式把 N ∣ x(Kx+B) 改写成 S ∣ x(x-R)。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {N K B x y g k G J t m n p q : ℕ} {R S : ℤ}

def reducedMod (N K : ℕ) := N / K.gcd N

def targetResidue (N K B : ℕ) : ℤ :=
  -((K / K.gcd N).gcdA (reducedMod N K)) * ↑(B / K.gcd N : ℕ)

def residueHit (S : ℤ) (R : ℤ) (x : ℕ) := S ∣ (x : ℤ) * (x - R)

theorem reducedMod_pos (hN : 0 < N) (K : ℕ) : 0 < reducedMod N K :=
  Nat.div_pos (Nat.gcd_le_right _ hN) (Nat.gcd_pos_of_pos_right _ hN)

theorem residue_iff (hN : 0 < N) (hd : K.gcd N ∣ B) :
    N ∣ x * (K * x + B) ↔ residueHit (reducedMod N K) (targetResidue N K B) x := by
  let D := K.gcd N
  let a := K / D
  let b := B / D
  let s := reducedMod N K
  have hD : 0 < D := Nat.gcd_pos_of_pos_right _ hN
  have hc : a.Coprime s := Nat.coprime_div_gcd_div_gcd hD
  have hu := Nat.gcd_eq_gcd_ab a s
  rw [hc.gcd_eq_one, Nat.cast_one] at hu
  have h₀ : D * (x * (a * x + b)) = x * (K * x + B) := by
    rw [mul_left_comm, mul_add, ← mul_assoc, show D * a = K from
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), show D * b = B from Nat.mul_div_cancel' hd]
  have h₁ : D * s = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hf : N ∣ x * (K * x + B) ↔ (s : ℤ) ∣ (x : ℤ) * (a * x + b) := by
    exact_mod_cast (show N ∣ x * (K * x + B) ↔ s ∣ x * (a * x + b) by
      rw [← Nat.mul_dvd_mul_iff_left hD (b := s), h₀, h₁])
  rw [hf]
  change _ ↔ (s : ℤ) ∣ (x : ℤ) * (x - -a.gcdA s * b)
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨a.gcdA s * z + a.gcdB s * x ^ 2, ?_⟩
    linear_combination (a.gcdA s) * hz + (x : ℤ)^2 * hu
  · rintro ⟨z,hz⟩
    refine ⟨a * z + a.gcdB s * x * b, ?_⟩
    linear_combination (a : ℤ) * hz + (x : ℤ) * b * hu

theorem residue_sep (hx : residueHit S R x) (hy : residueHit S R y) :
    S ∣ (x : ℤ) * y * (y - x) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨x * v - y * u, ?_⟩
  linear_combination (x : ℤ) * hv - (y : ℤ) * hu

/-- 两个不同解所需的最小跨度。 -/
theorem residue_pair (h : 0 < x) (hxy : x < y)
    (hx : residueHit N R x) (hy : residueHit N R y) :
    N ≤ x * y * (y - x) ∧ 4 * N ≤ y ^ 3 := by
  have hd : N ∣ x * y * (y - x) := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hxy.le]
    exact residue_sep hx hy
  have hb := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos h (h.trans hxy)) (Nat.sub_pos_of_lt hxy)) hd
  refine ⟨hb, ?_⟩
  zify [hxy.le] at hb ⊢
  nlinarith only [hb, mul_nonneg (Int.natCast_nonneg y) (sq_nonneg ((y : ℤ) - 2*x))]

theorem residue_unique {U : ℕ} (hU : U ^ 3 < 4 * N)
    (hx : residueHit N R x) (hy : residueHit N R y)
    (h₁ : 0 < x) (h₂ : 0 < y) (h₃ : x ≤ U) (h₄ : y ≤ U) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (hU.not_ge ((residue_pair h₁ h hx hy).2.trans (Nat.pow_le_pow_left h₄ 3)))
  · exact h
  · exact False.elim (hU.not_ge ((residue_pair h₂ h hy hx).2.trans (Nat.pow_le_pow_left h₃ 3)))

theorem complement_residue_iff (hg : 0 < g) (ht : 0 < t) (he : g * t = G)
    (hv : J.gcd (sqScale G k ^ 2) = sqScale G k * (offsetMoment k).gcd (sqScale G k))
    (E : ℕ) :
    let K := complementCoeff k G J
    let N := sqScale G k
    sqScale g k ^ 2 ∣ sqUnit g k * J + sqScale g k * (E * offsetMoment k) ↔
      residueHit (reducedMod N K) (targetResidue N K (E * offsetMoment k)) (t ^ 2) := by
  intro K N
  have hG : 0 < G := he ▸ Nat.mul_pos hg ht
  rw [complement_iff hg ht he (coeff_from_profile hG hv)]
  exact residue_iff (pow_pos (reducedScale_pos _ hG) _)
    ((coeff_profile hG hv).dvd.trans (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _))

end Erdos677.Ray
