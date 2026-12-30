module
public import MovingPolynomial
public import MovingLogPower

/-! The exact discrete price bound at integer inputs, with one
exponent uniform over degrees three and four. This is independent of
the original Erdős project and can be imported into it after version
alignment. -/
@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry
open Polynomial UniqueFactorizationMonoid
open Erdos677.OpenAIBridge

theorem uniform_integer_price :
    ∃ e : ℕ, ∀ (p : ℤ[X]) (z : ℤ) (H : ℕ),
      (p.natDegree = 3 ∨ p.natDegree = 4) →
      (p.map (Int.castRingHom ℚ)).Separable →
      2 ≤ H → (∀ i, (p.coeff i).natAbs ≤ H) → p.eval z ≠ 0 →
      z.natAbs ^ (4*p.natDegree-5) ≤ H^e * radical (p.eval z).natAbs ^ 4 := by
  obtain ⟨C3,h3⟩ := uniform_moving_polynomial 3 (by norm_num) (1/4) (by norm_num)
  obtain ⟨C4,h4⟩ := uniform_moving_polynomial 4 (by norm_num) (1/4) (by norm_num)
  let C := max C3 C4
  obtain ⟨e,he⟩ := logPriceToPower C
  refine ⟨e, ?_⟩
  intro p z H hd hsep hH hcoeff hv
  by_cases hz : z = 0
  · have hExp : 4*p.natDegree-5 ≠ 0 := by omega
    simp [hz,hExp]
  have hall : ∀ (d : ℕ), (d=3 ∨ d=4) → ∀ s : MovingPolynomialPoint d,
      (((d-1 : ℕ) : ℝ)-1/4)*rationalLogHeight s.q ≤ logRad s.value + C*s.cost := by
    intro d hd
    rcases hd with rfl|rfl <;> intro s
    · exact (h3 s).trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [s.cost_ge])) _)
    · exact (h4 s).trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [s.cost_ge])) _)
  let d := p.natDegree
  have hs : p.eval₂ (Int.castRingHom ℚ) (z : ℚ) ≠ 0 := by
    rw [Polynomial.eval₂_at_intCast]
    exact Int.cast_ne_zero.mpr hv
  let s : MovingPolynomialPoint d := ⟨p,z,H,rfl,hsep,hs,by omega,hcoeff⟩
  have hq : rationalLogHeight s.q = Real.log (z.natAbs : ℝ) := by
    simp only [rationalLogHeight,s,Rat.num_intCast,Rat.den_intCast]
    rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz))]
  have hval : s.value = p.eval z := by
    have h := s.value_cast
    simp only [s,Rat.den_intCast,Nat.cast_one,one_pow,one_mul] at h
    rw [Polynomial.eval₂_at_intCast] at h
    change (s.value : ℚ) = ((p.eval z : ℤ) : ℚ) at h
    exact_mod_cast h
  have hcost : s.cost = 1 + Real.log (H : ℝ) := rfl
  have hcost0 : 0 ≤ s.cost := by linarith [s.cost_ge]
  have hmain := hall d hd s
  rw [hq,hval,hcost] at hmain
  have hdd : 2 ≤ d := by omega
  have hcast : ((d-1 : ℕ) : ℝ) = (d : ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]
  rw [hcast] at hmain
  exact he z.natAbs d H (radical (p.eval z).natAbs) (Int.natAbs_pos.mpr hz) hdd hH
    (Nat.radical_pos _) hmain

#print axioms uniform_integer_price
end OAI.NumberTheory.Vojta.Geometry
