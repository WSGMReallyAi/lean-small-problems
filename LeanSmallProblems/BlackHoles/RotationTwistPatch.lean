module
public import LeanSmallProblems.BlackHoles.RotationAxisBarrier

/-! # Covering the null set of the electromagnetic logarithms -/
@[expose] public section
noncomputable section
namespace RotationTwistPatch
open Set

theorem pure {g x y z : ℝ} (hp : x * y = 0) :
    g / 2 * x * y * (x ^ 2 - y ^ 2) * (2 * z) ^ 2 = 0 := by
  rcases mul_eq_zero.mp hp with h | h <;> simp [h]

/-- With both orientations active at one label, every other label
has a strictly positive interaction with at least one of them. -/
theorem isolated {g x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : (1 - g) * x * a = 0) (h2 : (1 + g) * y * a = 0) : a = 0 := by
  by_contra ha
  have h := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right ha)).resolve_right hx.ne'
  have k := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right ha)).resolve_right hy.ne'
  linarith

theorem central_positive {D H u K : ℝ} (hk : 0 ≤ K) (h : D ≠ 0 ∨ H ≠ 0) :
    0 < D ^ 2 + (D - 4 * H) ^ 2 + 4 * u ^ 2 * K := by
  have he := show 0 ≤ 4 * u ^ 2 * K by positivity
  by_cases hd : D = 0
  · have ht := h.resolve_left (not_not.mpr hd)
    have h1 : D - 4 * H ≠ 0 := by intro h0; apply ht; linarith
    linarith [sq_pos_of_ne_zero h1, sq_nonneg D]
  · linarith [sq_pos_of_ne_zero hd, sq_nonneg (D - 4 * H)]

/-- At vanishing gradient and Laplacian of a switching variable the
cross terms of the product rule disappear. -/
theorem switch (f g h i j k a b : ℝ) (ha : a = 0) (hb : b = 0) :
    f * k + 2 * g * a * j + (h * a ^ 2 + g * b) * i = f * k := by
  simp [ha,hb]

variable {X : Type*} [TopologicalSpace X] {K : Set X}

/-- A positive correction on the zero set gives a uniform margin on a compact set. -/
theorem combine (hk : IsCompact K) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x ∈ K, 0 ≤ f x) (hp : ∀ x ∈ K, f x = 0 → 0 < g x) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ x ∈ K, c ≤ n * f x + g x := by
  let U (n : ℕ) := {x | 0 < n * max (f x) 0 + g x}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_lt continuous_const
    fun_prop
  have hsub : K ⊆ ⋃ n, U n := by
    intro x hx
    apply mem_iUnion.mpr
    rcases (hn x hx).eq_or_lt with h | h
    · exact ⟨0, by simpa [U] using hp x hx h.symm⟩
    obtain ⟨n,he⟩ := exists_nat_gt (-g x / f x)
    refine ⟨n, ?_⟩
    change 0 < (n : ℝ) * max (f x) 0 + g x
    rw [max_eq_left h.le]
    linarith [(div_lt_iff₀ h).mp he]
  have hm : Monotone U := by
    intro n m h x hx
    exact lt_of_lt_of_le (show 0 < (n : ℝ) * max (f x) 0 + g x from hx)
      (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (le_max_right _ _)) _)
  obtain ⟨n,hn'⟩ := hk.elim_directed_cover U ho hsub hm.directed_le
  refine ⟨n, ?_⟩
  apply hk.exists_forall_le' (f := fun x => n * f x + g x) (by fun_prop)
  intro x hx
  simpa [U, max_eq_left (hn x hx)] using hn' hx

end RotationTwistPatch
