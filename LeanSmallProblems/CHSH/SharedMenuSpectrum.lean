module
public import LeanSmallProblems.CHSH.SharedBinaryMenu
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # The companion matrix for mixed outcome menus

The score construction uses a gate with g ≥ 3 letters and a shift R
satisfying R^g = 1 + R. No positive power of R has an integral
eigenvalue. This also controls a commuting permutation of arbitrary order.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.MenuSpectrum
open Module
open scoped ComplexConjugate

/-- An integer with an integral inverse in the complex numbers is a unit. -/
theorem unit_of_inverse {a : ℤ} {z : ℂ} (h : (a : ℂ) * z = 1)
    (hz : IsIntegral ℤ z) : IsUnit a := by
  have ha : (a : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hq : IsIntegral ℤ ((a : ℚ)⁻¹) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [map_inv₀, map_intCast, inv_eq_of_mul_eq_one_right h]
    exact hz
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hb' : (b : ℚ) = (a : ℚ)⁻¹ := by simpa using hb
  have hn : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hu : a * b = 1 := by
    exact_mod_cast (show (a : ℚ) * b = 1 by rw [hb', mul_inv_cancel₀ hn])
  exact isUnit_iff_exists_inv.mpr ⟨b, hu⟩

/-- There is no unit-circle root, independently of the parity of g. -/
theorem off_circle {g : ℕ} {z : ℂ} (hz : z ^ g = 1 + z) (hn : ‖z‖ = 1) : False := by
  have hc : ∀ u : ℂ, ‖u‖ = 1 → u * conj u = 1 := by
    intro u hu
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  have h₁ := hc z hn
  have h₂ := hc (1 + z) (by rw [← hz, norm_pow, hn, one_pow])
  rw [map_add, map_one] at h₂
  have h₃ : z^2 + z + 1 = 0 := by
    linear_combination z * h₂ - (1 + z) * h₁
  have hcub : z ^ 3 = 1 := by linear_combination (z - 1) * h₃
  have hp : (1 + z) ^ 3 = 1 := by rw [← hz, ← pow_mul, mul_comm, pow_mul, hcub, one_pow]
  have hh : (1 + z) ^ 3 = -1 := by linear_combination (z + 2) * h₃
  rw [hp] at hh
  norm_num at hh

/-- The scalar form used in the exclusion of nonconstant score blocks. -/
theorem no_integer_power {g p : ℕ} (hg : 0 < g) (hp : 0 < p)
    {z : ℂ} (hz : z ^ g = 1 + z) (a : ℤ) (ha : z ^ p = a) : False := by
  have iz : IsIntegral ℤ z :=
    IsIntegral.of_pow hp (ha.symm ▸ (show IsIntegral ℤ (a : ℂ) by
      simpa using isIntegral_algebraMap (A := ℂ) (R := ℤ) (x := a)))
  have hi : z * (z ^ (g - 1) - 1) = 1 := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hg, hz]
    ring
  have hu : IsUnit a := unit_of_inverse
    (z := (z ^ (g - 1) - 1) ^ p) (by rw [← ha, ← mul_pow, hi, one_pow])
    (((iz.pow _).sub isIntegral_one).pow _)
  apply off_circle hz
  apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hp.ne').mp
  rw [← norm_pow, ha, one_pow]
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem iterate_smul (F : End ℂ V) (x : V) (z : ℂ) (h : F x = z • x) (p : ℕ) :
    (F ^ p) x = z ^ p • x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]

variable [FiniteDimensional ℂ V]

/-- Restrict to one eigenspace of a power before selecting an eigenvector.
No diagonalizability of the gate is required. -/
theorem power_exclusion (R : End ℂ V) {g p : ℕ} (hg : 0 < g) (hp : 0 < p)
    (hR : R ^ g = 1 + R) (a : ℤ) (v : V) (hv : (R ^ p) v = (a : ℂ) • v) :
    v = 0 := by
  let U := (R ^ p).eigenspace (a : ℂ)
  have hr : ∀ u ∈ U, R u ∈ U := by
    intro u hu
    rw [show U = _ from rfl, End.mem_eigenspace_iff] at hu ⊢
    rw [← mul_apply_eq_comp, (Commute.refl R |>.pow_left p).eq, mul_apply_eq_comp,
      hu, map_smul]
  by_contra h
  have hu : v ∈ U := End.mem_eigenspace_iff.mpr hv
  let : Nontrivial U := ⟨⟨⟨v, hu⟩, 0, fun he => h (congrArg Subtype.val he)⟩⟩
  obtain ⟨z, hz⟩ := End.exists_eigenvalue (R.restrict hr)
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hn : (w : V) ≠ 0 := fun he => hw.2 (Subtype.ext he)
  have he : R w = z • (w : V) := congrArg Subtype.val hw.apply_eq_smul
  have heq : z ^ g = 1 + z := by
    apply smul_left_injective ℂ hn
    change z ^ g • (w : V) = (1 + z) • (w : V)
    rw [← iterate_smul R _ z he, hR, LinearMap.add_apply, one_apply_eq_self, he,
      add_smul, one_smul]
  apply no_integer_power hg hp heq a
  apply smul_left_injective ℂ hn
  exact (iterate_smul R _ z he p).symm.trans (End.mem_eigenspace_iff.mp w.property)

/-- On all ordinary nonconstant blocks the score operator is an integer
times the identity plus a commuting periodic map times R or R^g. -/
theorem mixed_block (R Y : End ℂ V) {g p k : ℕ} (hg : 0 < g)
    (hR : R ^ g = 1 + R) (hp : 0 < p) (hY : Y ^ p = 1)
    (hc : Commute Y R) (hk : 0 < k) (a : ℤ) (v : V)
    (hv : (a : ℂ) • v + Y ((R ^ k) v) = 0) : v = 0 := by
  have hv' : (Y * R ^ k) v = (↑(-a) : ℂ) • v := by
    rw [mul_apply_eq_comp, Int.cast_neg, neg_smul]
    exact eq_neg_of_add_eq_zero_right hv
  have h := iterate_smul (Y * R ^ k) v _ hv' p
  rw [(hc.pow_right k).mul_pow, hY, one_mul, ← pow_mul, ← Int.cast_pow] at h
  exact power_exclusion R hg (Nat.mul_pos hk hp) hR ((-a) ^ p) v h

end

section Shift
variable (K : Type*) [CommRing K] (V : Type*) [AddCommGroup V] [Module K V]
variable (g : ℕ) (hg : 2 ≤ g)

/-- The actual gate on g letters. The last row sums the first two values. -/
def shift : End K (Fin g → V) where
  toFun x i := if h : i.val + 1 < g then x ⟨i.val + 1, h⟩
    else x ⟨0, by omega⟩ + x ⟨1, by omega⟩
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split <;> abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp [smul_add]

variable {V g}
theorem shift_forward (x : Fin g → V) (i : Fin g) (h : i.val + 1 < g) :
    shift K V g hg x i = x ⟨i.val + 1, h⟩ := by
  simp [shift, h]

theorem shift_wrap (x : Fin g → V) (i : Fin g) (h : i.val + 1 = g) :
    shift K V g hg x i = x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
  simp [shift, h]

theorem shift_first (x : Fin g → V) (k : ℕ) (hk : k < g) :
    ((shift K V g hg) ^ k) x ⟨0, by omega⟩ = x ⟨k, hk⟩ := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih _ (by omega)]
    exact shift_forward K hg x _ hk

/-- Prove the companion identity by shifting the zeroth evaluation. -/
theorem shift_relation : (shift K V g hg) ^ g = 1 + shift K V g hg := by
  let R := shift K V g hg
  let o : Fin g := ⟨0, by omega⟩
  have first (x : Fin g → V) : (R ^ g) x o = x o + R x o := by
    have hh : g - 1 + 1 = g := by omega
    calc
      _ = (R ^ (g - 1)) (R x) o := by
        rw [← mul_apply_eq_comp, ← pow_succ, hh]
      _ = R x ⟨g - 1, by omega⟩ := shift_first K hg _ _ _
      _ = x o + R x o := by
        have h₁ := shift_wrap K hg x ⟨g - 1, by omega⟩ hh
        have h₂ := shift_forward K hg x o (by simp [o]; omega)
        change R x _ = _ at h₁
        change R x o = _ at h₂
        rw [h₁, h₂]
  apply LinearMap.ext
  intro x
  funext i
  change (R ^ g) x i = x i + R x i
  calc
    _ = (R ^ i.val) ((R ^ g) x) o := (shift_first K hg _ _ i.isLt).symm
    _ = (R ^ g) ((R ^ i.val) x) o := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add,
        Nat.add_comm i.val g]
    _ = x i + R x i := by
      rw [first, ← mul_apply_eq_comp R, ← pow_succ', pow_succ, mul_apply_eq_comp]
      exact congrArg₂ (· + ·) (shift_first K hg _ _ i.isLt) (shift_first K hg _ _ i.isLt)

end Shift

end CHSH.Quantum.Shared.MenuSpectrum
