module

public import LeanSmallProblems.CHSH.SpinSharp

/-!
# Uniform error with at most one active receiver

For an arbitrary target the optimal-error decision problem reduces to an
exact branch test after soft thresholding. In a signed cap, all finite
weighted inequalities on the thresholded table suffice.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Error
open Spin

universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L I J : Type*} {o : L → I} {a : L → E} {t : L → ℝ} {δ : ℝ}

def cut (δ x : ℝ) := max (|x| - δ) 0

def Near (δ : ℝ) (o : L → I) (a : L → E) (t : L → ℝ) : Prop :=
  ∃ y, Global.Compressed o a y ∧ ∀ j, |t j - y j| ≤ δ

lemma cut_le {x y : ℝ} (h : |x - y| ≤ δ) : cut δ x ≤ |y| := by
  refine max_le (sub_le_iff_le_add'.mpr ?_) (abs_nonneg _)
  simpa using (abs_add_le (x - y) y).trans (add_le_add_left h |y|)

lemma restore (hd : 0 ≤ δ) (x : ℝ) :
    ∃ y : ℝ, |x - y| ≤ δ ∧ y ^ 2 = cut δ x ^ 2 := by
  by_cases h : |x| ≤ δ
  · exact ⟨0, by simpa using h, by simp [cut, max_eq_right (sub_nonpos.mpr h)]⟩
  rw [cut, max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact ⟨x - δ, by rw [sub_sub_cancel, abs_of_nonneg hd], rfl⟩
  rw [abs_of_nonpos hx]
  exact ⟨x + δ, by simp [abs_of_nonneg hd], by ring⟩

/-- Exact tolerance test in any finite-dimensional containing space. -/
theorem near_iff (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (mem : ∀ j, a j ∈ V) :
    Near δ o a t ↔
      Cap.Fits o (fun j => (⟨a j, mem j⟩ : V)) (fun j => cut δ (t j) ^ 2) := by
  let m : L → V := fun j => ⟨a j, mem j⟩
  constructor
  · rintro ⟨_, ⟨K, g, sp, s, one, rfl⟩, err⟩
    obtain ⟨k, x, hx, h⟩ := (s.pull V.subtypeₗᵢ).toFits (n := m) one (fun j => unit j)
    refine ⟨k, x, hx, fun j => le_trans ?_ (h j)⟩
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (show 0 ≤ cut δ (t j) from le_max_right _ _)]
                           exact cut_le (err j))
  · intro fit
    choose y err eq using fun j => restore hd (t j)
    refine ⟨y, Global.extend_single V mem (realize (n := m) (fun j => unit j) ?_), err⟩
    simpa only [eq] using fit

theorem weighted_iff [DecidableEq I] (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (mem : ∀ j, a j ∈ V)
    {z : V} (hz : ‖z‖ = 1) (cap : ∀ j, 1 / 2 ≤ ⟪(⟨a j, mem j⟩ : V), z⟫ ^ 2) :
    Near δ o a t ↔ ∀ F : Finset L,
      Cap.Tests (fun j : F => o j) (fun j => (⟨a j, mem j⟩ : V)) (fun j => cut δ (t j)) := by
  rw [near_iff unit hd V mem, Cap.fits_iff]
  exact Cap.all_iff _ _ _ (fun j => unit j) hz cap

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma move_entry (s : Strategy E H o) (a b : L → E) (j : L) :
    |s.table a j - s.table b j| ≤ ‖a j - b j‖ := by
  have hb : ‖s.B j s.w‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← real_inner_self_eq_norm_sq, one_pow]
    exact ((s.hb j).bound _).trans_eq s.unit
  have ha : ‖s.A (a j - b j) s.w‖ = ‖a j - b j‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, s.ha.data.diag, s.unit, mul_one,
      real_inner_self_eq_norm_sq]
  unfold Strategy.table
  rw [← inner_sub_left, ← LinearMap.sub_apply, ← map_sub]
  exact (abs_real_inner_le_norm _ _).trans
    (by rw [ha]; exact mul_le_of_le_one_right (norm_nonneg _) hb)

/-- A nearby family transfers a guarantee, paying once for the input
and once for the compressed output. Both spaces can be incomplete. -/
theorem transfer (s : Strategy E H o) {b : L → E} {η : ℝ}
    (close : ∀ j, ‖a j - b j‖ ≤ η) (h : Near δ o b (s.table b)) :
    Near (δ + 2 * η) o a (s.table a) := by
  obtain ⟨_, ⟨K, g, sp, q, one, rfl⟩, err⟩ := h
  refine ⟨q.table a, ⟨K, g, sp, q, one, rfl⟩, fun j => ?_⟩
  have h₁ := abs_le.mp ((move_entry s a b j).trans (close j))
  have h₂ := abs_le.mp ((move_entry q a b j).trans (close j))
  have h₃ := abs_le.mp (err j)
  rw [abs_le]
  constructor <;> linarith

theorem nearby_exact {n m : J → E} (unit : ∀ j, ‖m j‖ = 1)
    (good : Paper.Region m) {η : ℝ} (close : ∀ j, ‖n j - m j‖ ≤ η)
    (f : L → J) (s : Strategy E H o) :
    Near (2 * η) o (n ∘ f) (s.table (n ∘ f)) := by
  obtain ⟨small, cap⟩ := Paper.region_iff.mp good
  have h := Global.compress_strategy (fun j => Paper.inner_unit.mpr (unit j)) small cap f o s
  rw [← zero_add (2 * η)]
  exact transfer (b := m ∘ f) (a := n ∘ f) s (fun j => close (f j))
    ⟨_, h, fun j => by simp⟩

end CHSH.Quantum.Error
