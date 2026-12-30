module
public import MovingPrice
public import Mathlib.FieldTheory.Separable

/-! Exact coefficient-height and separability checks for three distinct
integer linear factors and two distinct, individually separable integer
quadratic factors. These give the two application-specific Price rules
with one shared exponent. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry
open Polynomial Finset UniqueFactorizationMonoid

noncomputable def linPoly (A B : ℤ) : ℤ[X] := C A * X + C B
noncomputable def quadPoly (A B C₀ : ℤ) : ℤ[X] := C A * X^2 + C B * X + C C₀
def linCost (A B : ℤ) : ℕ := 1+A.natAbs+B.natAbs
def quadCost (A B C : ℤ) : ℕ := linCost A B + C.natAbs
def pairCross (A B C D E F : ℤ) : ℤ :=
  (A*F-D*C)^2-(A*E-D*B)*(B*F-C*E)

theorem linPoly_deg {A B : ℤ} (ha : A ≠ 0) : (linPoly A B).natDegree = 1 := by
  unfold linPoly
  have h : (C A * X : ℤ[X]).natDegree = 1 := by simp [natDegree_mul,ha]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h]; simp),h]

theorem quadPoly_deg {A B C₀ : ℤ} (ha : A ≠ 0) : (quadPoly A B C₀).natDegree = 2 := by
  unfold quadPoly
  have h : (C A * X^2 : ℤ[X]).natDegree = 2 := by simp [natDegree_mul,ha]
  have hB : (C B * X : ℤ[X]).natDegree ≤ 1 := by
    exact natDegree_mul_le.trans (by simp)
  have hh : (C A * X^2 + C B * X : ℤ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hh]; simp),hh]

theorem linPoly_coeff (A B : ℤ) (i : ℕ) :
    ((linPoly A B).coeff i).natAbs ≤ linCost A B := by
  unfold linPoly linCost
  rw [coeff_add]
  apply (Int.natAbs_add_le _ _).trans
  simp only [coeff_C_mul,coeff_X,coeff_C]
  split_ifs <;> simp <;> omega

theorem quadPoly_coeff (A B C₀ : ℤ) (i : ℕ) :
    ((quadPoly A B C₀).coeff i).natAbs ≤ quadCost A B C₀ := by
  unfold quadPoly quadCost linCost
  rw [coeff_add,coeff_add]
  apply (Int.natAbs_add_le _ _).trans
  apply (Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans
  simp only [coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]
  split_ifs <;> simp <;> omega

theorem coeff_mul_bound (p q : ℤ[X]) (P Q d : ℕ) (hdeg : (p*q).natDegree ≤ d)
    (hp : ∀ i, (p.coeff i).natAbs ≤ P) (hq : ∀ i, (q.coeff i).natAbs ≤ Q) (n : ℕ) :
    ((p*q).coeff n).natAbs ≤ (d+1)*P*Q := by
  by_cases hn : n ≤ d
  · rw [coeff_mul]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.HasAntidiagonal.antidiagonal n, P*Q := Finset.sum_le_sum fun i _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hp i.1) (hq i.2)
      _ = (n+1)*(P*Q) := by simp
      _ ≤ (d+1)*P*Q := by simpa [mul_assoc] using Nat.mul_le_mul_right (P*Q) (Nat.succ_le_succ hn)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (lt_of_not_ge hn)),Int.natAbs_zero]
    exact Nat.zero_le _

theorem linPoly_separable {A B : ℤ} (ha : A ≠ 0) :
    ((linPoly A B).map (Int.castRingHom ℚ)).Separable := by
  rw [separable_def,Polynomial.isCoprime_iff_aeval_ne_zero]
  intro K _ _ _ x
  letI : CharZero K := algebraRat.charZero K
  right
  simpa [linPoly,derivative_add,derivative_mul] using (Int.cast_ne_zero.mpr ha : (A : K) ≠ 0)

theorem linPair_coprime {A B C D : ℤ} (h : A*D ≠ C*B) :
    IsCoprime ((linPoly A B).map (Int.castRingHom ℚ)) ((linPoly C D).map (Int.castRingHom ℚ)) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero]
  intro K _ _ _ x
  letI : CharZero K := algebraRat.charZero K
  by_contra! hh
  simp [linPoly] at hh
  have hzero : (A : K)*D=(C : K)*B := by linear_combination A*hh.2-C*hh.1
  apply h
  exact_mod_cast hzero

theorem quadPoly_separable {A B C₀ : ℤ} (h : B^2 ≠ 4*A*C₀) :
    ((quadPoly A B C₀).map (Int.castRingHom ℚ)).Separable := by
  rw [separable_def,Polynomial.isCoprime_iff_aeval_ne_zero]
  intro K _ _ _ x
  letI : CharZero K := algebraRat.charZero K
  by_contra! hh
  simp [quadPoly,derivative_add,derivative_mul] at hh
  have h1 : (A : K)*x^2 + B*x + C₀=0 := hh.1
  have h2 : (2 : K)*A*x+B=0 := by linear_combination hh.2
  have hzero : (B : K)^2=4*A*C₀ := by
    linear_combination (2*A*x+B)*h2-4*A*h1
  apply h
  exact_mod_cast hzero

theorem quadPair_coprime {A B C₀ D E F : ℤ} (h : pairCross A B C₀ D E F ≠ 0) :
    IsCoprime ((quadPoly A B C₀).map (Int.castRingHom ℚ)) ((quadPoly D E F).map (Int.castRingHom ℚ)) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero]
  intro K _ _ _ x
  letI : CharZero K := algebraRat.charZero K
  by_contra! hh
  simp [quadPoly] at hh
  let u : K := A*E-D*B
  let v : K := A*F-D*C₀
  let w : K := B*F-C₀*E
  have h1 : u*x+v=0 := by dsimp [u,v]; linear_combination A*hh.2-D*hh.1
  have h2 : u*x^2-w=0 := by dsimp [u,w]; linear_combination E*hh.1-B*hh.2
  have hzero : v^2-u*w=0 := by
    linear_combination (v-u*x)*h1+u*h2
  unfold pairCross at h
  dsimp only [u,v,w] at hzero
  apply h
  exact_mod_cast hzero

theorem uniform_factor_price :
    ∃ e : ℕ,
      (∀ A B C D E F z : ℤ, A ≠ 0 → C ≠ 0 → E ≠ 0 →
        A*D ≠ C*B → A*F ≠ E*B → C*F ≠ E*D →
        let g := (A*z+B)*(C*z+D)*(E*z+F)
        g ≠ 0 →
        z.natAbs^7 ≤ (linCost A B * linCost C D * linCost E F)^e * radical g.natAbs^4) ∧
      (∀ A B C D E F z : ℤ, A ≠ 0 → D ≠ 0 →
        B^2 ≠ 4*A*C → E^2 ≠ 4*D*F → pairCross A B C D E F ≠ 0 →
        let g := (A*z^2+B*z+C)*(D*z^2+E*z+F)
        g ≠ 0 →
        z.natAbs^11 ≤ (quadCost A B C * quadCost D E F)^e * radical g.natAbs^4) := by
  obtain ⟨e,he⟩ := uniform_integer_price
  refine ⟨5*e, ?_, ?_⟩
  · intro A B C D E F z ha hc he' h1 h2 h3 g hg
    let p := linPoly A B * linPoly C D * linPoly E F
    let H := linCost A B * linCost C D * linCost E F
    have hnA : linPoly A B ≠ 0 := by intro h; have hh := linPoly_deg (B := B) ha; simp [h] at hh
    have hnC : linPoly C D ≠ 0 := by intro h; have hh := linPoly_deg (B := D) hc; simp [h] at hh
    have hnE : linPoly E F ≠ 0 := by intro h; have hh := linPoly_deg (B := F) he'; simp [h] at hh
    have hpdeg : p.natDegree = 3 := by
      unfold p
      rw [natDegree_mul (mul_ne_zero hnA hnC) hnE,natDegree_mul hnA hnC,linPoly_deg ha,linPoly_deg hc,linPoly_deg he']
    have hpsep : (p.map (Int.castRingHom ℚ)).Separable := by
      unfold p
      rw [Polynomial.map_mul,Polynomial.map_mul]
      exact ((linPoly_separable ha).mul (linPoly_separable hc) (linPair_coprime h1)).mul
        (linPoly_separable he') ((linPair_coprime h2).mul_left (linPair_coprime h3))
    have hH : 2 ≤ H := by
      have hA : 2 ≤ linCost A B := by unfold linCost; omega
      have hC : 1 ≤ linCost C D := by unfold linCost; omega
      have hE : 1 ≤ linCost E F := by unfold linCost; omega
      exact (Nat.mul_le_mul (Nat.mul_le_mul hA hC) hE)
    have hv : p.eval z = g := by simp [p,g,linPoly]
    have hb : ∀ i, (p.coeff i).natAbs ≤ 12*H := by
      intro i
      have hdeg : (linPoly A B * linPoly C D).natDegree ≤ 2 := by
        rw [natDegree_mul hnA hnC,linPoly_deg ha,linPoly_deg hc]
      have hh := coeff_mul_bound (linPoly A B * linPoly C D) (linPoly E F)
        (3*linCost A B*linCost C D) (linCost E F) 3 hpdeg.le
        (coeff_mul_bound _ _ _ _ _ hdeg (linPoly_coeff A B) (linPoly_coeff C D))
        (linPoly_coeff E F) i
      convert hh using 1 <;> unfold H <;> ring
    have h := he p z (12*H) (Or.inl hpdeg) hpsep (by omega) hb (by simpa [hv] using hg)
    rw [hpdeg,hv] at h
    have hh : 12*H ≤ H^5 := by
      have hh := Nat.pow_le_pow_left hH 4
      have h12 : 12 ≤ H^4 := by omega
      simpa [pow_succ,mul_comm] using Nat.mul_le_mul_right H h12
    exact h.trans (by rw [pow_mul]; gcongr)
  · intro A B C D E F z ha hd h1 h2 h3 g hg
    let p := quadPoly A B C * quadPoly D E F
    let H := quadCost A B C * quadCost D E F
    have hnA : quadPoly A B C ≠ 0 := by intro h; have hh := quadPoly_deg (B := B) (C₀ := C) ha; simp [h] at hh
    have hnD : quadPoly D E F ≠ 0 := by intro h; have hh := quadPoly_deg (B := E) (C₀ := F) hd; simp [h] at hh
    have hpdeg : p.natDegree = 4 := by
      unfold p
      rw [natDegree_mul hnA hnD,quadPoly_deg ha,quadPoly_deg hd]
    have hpsep : (p.map (Int.castRingHom ℚ)).Separable := by
      unfold p
      rw [Polynomial.map_mul]
      exact (quadPoly_separable h1).mul (quadPoly_separable h2) (quadPair_coprime h3)
    have hH : 2 ≤ H := by
      have hA : 2 ≤ quadCost A B C := by unfold quadCost linCost; omega
      have hD : 1 ≤ quadCost D E F := by unfold quadCost linCost; omega
      exact Nat.mul_le_mul hA hD
    have hv : p.eval z = g := by simp [p,g,quadPoly]
    have hb : ∀ i, (p.coeff i).natAbs ≤ 12*H := by
      intro i
      have hh := coeff_mul_bound (quadPoly A B C) (quadPoly D E F)
        (quadCost A B C) (quadCost D E F) 4 hpdeg.le (quadPoly_coeff A B C) (quadPoly_coeff D E F) i
      apply hh.trans
      unfold H
      nlinarith
    have h := he p z (12*H) (Or.inr hpdeg) hpsep (by omega) hb (by simpa [hv] using hg)
    rw [hpdeg,hv] at h
    have hh : 12*H ≤ H^5 := by
      have hh := Nat.pow_le_pow_left hH 4
      have h12 : 12 ≤ H^4 := by omega
      simpa [pow_succ,mul_comm] using Nat.mul_le_mul_right H h12
    exact h.trans (by rw [pow_mul]; gcongr)

#print axioms uniform_factor_price
end OAI.NumberTheory.Vojta.Geometry
