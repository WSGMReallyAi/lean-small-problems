module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Finite price lists for nonnegative systems with a variable right hand side -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Unified

variable {I J : Type*} [Fintype I]

/-- Each test is linear in the residual. -/
def Pass (T : Finset (I → ℝ)) (b : I → ℝ) : Prop := ∀ w ∈ T, w ⬝ᵥ b ≤ 0

open scoped Classical in
/-- Eliminate a nonnegative multiple of a column.  Nonpositive rows stay.
For a positive and a strictly negative row combine them at zero slope. -/
def cancel (T : Finset (I → ℝ)) (a : I → ℝ) : Finset (I → ℝ) :=
  T.filter (fun w => w ⬝ᵥ a ≤ 0) ∪
    (((T.filter fun w => 0 < w ⬝ᵥ a) ×ˢ (T.filter fun v => v ⬝ᵥ a < 0)).image
      fun p => (-(p.2 ⬝ᵥ a)) • p.1 + (p.1 ⬝ᵥ a) • p.2)

theorem cancel_iff (T : Finset (I → ℝ)) (a b : I → ℝ) :
    Pass (cancel T a) b ↔ ∃ t : ℝ, 0 ≤ t ∧ Pass T (b - t • a) := by
  classical
  simp only [Pass, cancel, mem_union, mem_filter, mem_image, mem_product, Prod.exists,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have keep (v) (hv : v ∈ T) (hva : v ⬝ᵥ a ≤ 0) : v ⬝ᵥ b ≤ 0 :=
      h v (Or.inl ⟨hv, hva⟩)
    let S := (T.filter (fun w => 0 < w ⬝ᵥ a)).image fun w => (w ⬝ᵥ b) / (w ⬝ᵥ a)
    obtain ⟨t, ht, hm⟩ := exists_max_image (insert 0 S) id (insert_nonempty _ _)
    change ∀ t' ∈ insert 0 S, t' ≤ t at hm
    have ht0 := hm 0 (mem_insert_self _ _)
    refine ⟨t, ht0, fun v hv => ?_⟩
    rcases lt_trichotomy (v ⬝ᵥ a) 0 with hn | hz | hp
    · rcases mem_insert.mp ht with e | e
      · rw [e, zero_mul, sub_zero]
        exact keep v hv hn.le
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp e
        obtain ⟨hw, hw'⟩ := mem_filter.mp hw
        have hc := h ((-(v ⬝ᵥ a)) • w + (w ⬝ᵥ a) • v)
          (Or.inr ⟨w, v, ⟨⟨hw, hw'⟩, hv, hn⟩, rfl⟩)
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hc
        rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hw']
        linarith
    · rw [hz, mul_zero, sub_zero]
      exact keep v hv hz.le
    · rw [sub_nonpos, ← div_le_iff₀ hp]
      exact hm _ (mem_insert_of_mem (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hp⟩, rfl⟩))
  · rintro ⟨t, ht, h⟩ v (⟨hv, hn⟩ | ⟨u, w, ⟨⟨hu, hp⟩, hw, hn⟩, rfl⟩)
    · linarith [h v hv, mul_nonpos_of_nonneg_of_nonpos ht hn]
    · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hn.le) (h u hu),
        mul_nonpos_of_nonneg_of_nonpos hp.le (h w hw)]

theorem cancel_preserves (T : Finset (I → ℝ)) (a : I → ℝ)
    (P : (I → ℝ) → Prop) (h : ∀ w ∈ T, P w)
    (hc : ∀ u v : I → ℝ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P u → P v → P (s • u + t • v)) :
    ∀ w ∈ cancel T a, P w ∧ w ⬝ᵥ a ≤ 0 := by
  classical
  simp only [cancel, mem_union, mem_filter, mem_image, mem_product, Prod.exists]
  rintro w (⟨hw, hn⟩ | ⟨u, v, ⟨⟨hu, hp⟩, hv, hn⟩, rfl⟩)
  · exact ⟨h w hw, hn⟩
  · refine ⟨hc _ _ _ _ (neg_nonneg.mpr hn.le) hp.le (h u hu) (h v hv), ?_⟩
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact le_of_eq (by ring)

/-- This also works for signed initial tests, e.g. both directions of an equality. -/
theorem eliminate (A : J → I → ℝ) (s : Finset J) (T : Finset (I → ℝ))
    (P : (I → ℝ) → Prop) (h : ∀ w ∈ T, P w)
    (hc : ∀ u v : I → ℝ, ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → P u → P v → P (c • u + d • v)) :
    ∃ U : Finset (I → ℝ), (∀ w ∈ U, P w ∧ ∀ j ∈ s, w ⬝ᵥ A j ≤ 0) ∧
      ∀ b, Pass U b ↔ ∃ x : J → ℝ, 0 ≤ x ∧ Pass T (b - ∑ j ∈ s, x j • A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨T, fun w hw => ⟨h w hw, by simp⟩, fun b => by
      simp only [sum_empty, sub_zero]
      exact ⟨fun ht => ⟨0, le_rfl, ht⟩, fun ⟨_, _, ht⟩ => ht⟩⟩
  | @insert j s hj ih =>
    obtain ⟨U, hu, ih⟩ := ih
    have closed (u v : I → ℝ) (c d : ℝ) (hc' : 0 ≤ c) (hd : 0 ≤ d)
        (hu' : P u ∧ ∀ k ∈ s, u ⬝ᵥ A k ≤ 0) (hv' : P v ∧ ∀ k ∈ s, v ⬝ᵥ A k ≤ 0) :
        P (c • u + d • v) ∧ ∀ k ∈ s, (c • u + d • v) ⬝ᵥ A k ≤ 0 := by
      refine ⟨hc u v c d hc' hd hu'.1 hv'.1, fun k hk => ?_⟩
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc' (hu'.2 k hk))
        (mul_nonpos_of_nonneg_of_nonpos hd (hv'.2 k hk))
    refine ⟨cancel U (A j), ?_, fun b => ?_⟩
    · intro w hw
      obtain ⟨⟨hp, hs⟩, hj'⟩ := cancel_preserves U (A j) _ hu closed w hw
      exact ⟨hp, by simpa only [forall_mem_insert] using And.intro hj' hs⟩
    · simp only [cancel_iff, ih, sum_insert hj, ← sub_sub]
      constructor
      · rintro ⟨t, ht, x, hx, hx'⟩
        refine ⟨Function.update x j t, fun k => ?_, ?_⟩
        · by_cases hk : k = j
          · subst k
            simpa using ht
          · simpa [Function.update_of_ne hk] using hx k
        · rw [Function.update_self]
          rw [sum_congr (s₁ := s) (s₂ := s) (g := fun i => x i • A i) rfl (fun i hi => by
            rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)])]
          exact hx'
      · rintro ⟨x, hx, hx'⟩
        exact ⟨x j, hx j, x, hx, hx'⟩

/-- A finite, right-hand-side independent version of the alternative for inequalities. -/
theorem finite_prices (A : J → I → ℝ) (s : Finset J) :
    ∃ U : Finset (I → ℝ), (∀ w ∈ U, 0 ≤ w ∧ ∀ j ∈ s, w ⬝ᵥ A j ≤ 0) ∧
      ∀ b, Pass U b ↔ ∃ x : J → ℝ, 0 ≤ x ∧ b ≤ ∑ j ∈ s, x j • A j := by
  classical
  let T := univ.image fun i : I => Pi.single i (1 : ℝ)
  have hp (w) (hw : w ∈ T) : 0 ≤ w := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    intro j
    simp [Pi.single_apply]
    split <;> norm_num
  have eq (b : I → ℝ) : Pass T b ↔ b ≤ 0 := by
    simp [Pass, T, Pi.le_def]
  obtain ⟨U, hu, h⟩ := eliminate A s T (fun w => 0 ≤ w) hp (fun _ _ _ _ hc hd h₁ h₂ =>
    add_nonneg (smul_nonneg hc h₁) (smul_nonneg hd h₂))
  exact ⟨U, hu, fun b => by simp only [h, eq, sub_nonpos]⟩

theorem feasible_iff (A : J → I → ℝ) (s : Finset J) (b : I → ℝ) :
    (∃ x : J → ℝ, 0 ≤ x ∧ b ≤ ∑ j ∈ s, x j • A j) ↔
      ∀ w : I → ℝ, 0 ≤ w → (∀ j ∈ s, w ⬝ᵥ A j ≤ 0) → w ⬝ᵥ b ≤ 0 := by
  constructor
  · rintro ⟨x, hx, hb⟩ w hw ha
    have e : w ⬝ᵥ b ≤ w ⬝ᵥ (∑ j ∈ s, x j • A j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw i)
    rw [dotProduct_sum] at e
    refine e.trans (sum_nonpos fun i hi => ?_)
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hx i) (ha i hi)
  · intro h
    obtain ⟨U, hu, hU⟩ := finite_prices A s
    exact (hU b).mp (fun w hw => h w (hu w hw).1 (hu w hw).2)

/-- Any finite column subfamily has one finite equality test, uniform in the data. -/
theorem finite_eq_prices (A : J → I → ℝ) (s : Finset J) :
    ∃ U : Finset (I → ℝ), ∀ b, Pass U b ↔
      ∃ x : J → ℝ, 0 ≤ x ∧ b = ∑ j ∈ s, x j • A j := by
  classical
  let T := (univ.image fun i : I => Pi.single i (1 : ℝ)) ∪
    (univ.image fun i : I => Pi.single i (-1 : ℝ))
  have eq (b : I → ℝ) : Pass T b ↔ b = 0 := by
    simp only [T, Pass, forall_mem_union, forall_mem_image, mem_univ, true_implies,
      single_dotProduct, one_mul, neg_one_mul, neg_nonpos]
    exact ⟨fun ⟨h₁, h₂⟩ => le_antisymm h₁ h₂, by rintro rfl; simp⟩
  obtain ⟨U, -, h⟩ := eliminate A s T (fun _ => True) (by simp) (by simp)
  exact ⟨U, fun b => by simp only [h, eq, sub_eq_zero]⟩

end CHSH.Quantum.Shared.Unified
