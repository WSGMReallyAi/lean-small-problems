module
public import LeanSmallProblems.BlackHoles.RotationFirst

/-! # A simple, even first mode and a transverse charge source -/
@[expose] public section
noncomputable section
namespace RotationParity
open scoped RealInnerProductSpace
open RotationSpectrum RotationFirst
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T : E →L[ℝ] E}

def lo : ℝ := 626537 / 100000
def hi : ℝ := 6265383 / 1000000

def kernel (T : E →L[ℝ] E) (s : ℝ) (x : E) := s ^ 2 • T x = x

omit [CompleteSpace E] in
theorem pairing {s : ℝ} {x : E} (hx : kernel T s x) :
    s ^ 2 * ⟪T x, x⟫ = ⟪x, x⟫ := by
  rw [← real_inner_smul_left, show s ^ 2 • T x = x from hx]

theorem enclosure (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hl : ∀ x ≠ 0, lo ^ 2 * ⟪T x, x⟫ < ⟪x, x⟫)
    (hu : ∃ x, ⟪x, x⟫ < hi ^ 2 * ⟪T x, x⟫) :
    ∃ s, IsLeast (critical T) s ∧ lo < s ∧ s < hi := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨s, hm, h, _⟩ := first hc hs (by norm_num [hi] : 0 < hi) hx
  refine ⟨s, hm, ?_, h⟩
  obtain ⟨hp, y, hn, he⟩ := hm.1
  have ht := pairing (T := T) (s := s) (x := y) he
  have hc' := real_inner_self_pos.mpr hn
  rw [← ht] at hc'
  have hh := pos_of_mul_pos_right hc' (sq_nonneg _)
  by_contra! hh'
  linarith [hl y hn, mul_le_mul_of_nonneg_right (show s ^ 2 ≤ lo ^ 2 by nlinarith) hh.le]

omit [CompleteSpace E] in
theorem detected (L : E →ₗ[ℝ] ℝ)
    (hl : ∀ x ≠ 0, L x = 0 → hi ^ 2 * ⟪T x, x⟫ < ⟪x, x⟫)
    {s : ℝ} (hp : 0 < s) (hu : s ≤ hi) {x : E} (hn : x ≠ 0)
    (he : kernel T s x) : L x ≠ 0 := by
  intro hz
  have ht := pairing he
  have hc := real_inner_self_pos.mpr hn
  rw [← ht] at hc
  have hh := pos_of_mul_pos_right hc (sq_nonneg _)
  linarith [hl x hn hz, mul_le_mul_of_nonneg_right (show s ^ 2 ≤ hi ^ 2 by nlinarith) hh.le]

omit [CompleteSpace E] in
theorem simple (L : E →ₗ[ℝ] ℝ) {s : ℝ}
    (hd : ∀ x ≠ 0, kernel T s x → L x ≠ 0)
    {x : E} (hn : x ≠ 0) (he : kernel T s x) {y : E} (hy : kernel T s y) :
    y = (L y / L x) • x := by
  let c := L y / L x
  have hc : kernel T s (y - c • x) := by
    unfold kernel at *
    rw [map_sub, map_smul, smul_sub, hy, smul_comm, he]
  by_contra h
  apply hd _ (sub_ne_zero.mpr h) hc
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hd _ hn he), sub_self]

omit [CompleteSpace E] in
theorem even_mode (L : E →ₗ[ℝ] ℝ) (P : E →ₗ[ℝ] E)
    (ht : ∀ y, T (P y) = P (T y)) (hl : ∀ y, L (P y) = L y)
    {s : ℝ} (hd : ∀ x ≠ 0, kernel T s x → L x ≠ 0)
    {x : E} (hn : x ≠ 0) (he : kernel T s x) : P x = x := by
  have ha : kernel T s (P x) := by
    unfold kernel at *
    rw [ht, ← map_smul, he]
  rw [simple L hd hn he ha, hl, div_self (hd _ hn he), one_smul]

omit [CompleteSpace E] in
/-- The differentiated inhomogeneous equation is inconsistent if its
right hand side has a nonzero pairing with the kernel. -/
theorem obstruction (hs : T.IsSymmetric) {s : ℝ} {x f : E}
    (he : kernel T s x) (hf : ⟪x, f⟫ ≠ 0) :
    ¬ ∃ y : E, y - s ^ 2 • T y = f := by
  rintro ⟨y, rfl⟩
  apply hf
  rw [inner_sub_right, real_inner_smul_right, ← show ⟪T x, y⟫ = ⟪x, T y⟫ from hs _ _,
    ← real_inner_smul_left, show s ^ 2 • T x = x from he, sub_self]

end RotationParity
