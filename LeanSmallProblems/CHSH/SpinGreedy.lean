module

public import LeanSmallProblems.CHSH.SpinGram

/-! # Four separated axes from failure of a three-dimensional approximation -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Module
namespace CHSH.Quantum.Width
open Tilt

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : J → E} {r : ℝ} {x y z w : E}

def Within (n : J → E) (r : ℝ) : Prop :=
  ∃ V : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ V, finrank ℝ V ≤ 3 ∧
    ∀ i, ‖n i - V.starProjection (n i)‖ ≤ r

lemma shift (x y z w : E) (a : ℝ) :
    gram4 (x + a • y) y z w = gram4 x y z w := by
  simpa using shear x y z w 1 a

lemma shift_three (x y z w : E) (a b c : ℝ) :
    gram4 (x + a • y + b • z + c • w) y z w = gram4 x y z w := by
  rw [swap34, swap23, shift, swap23, swap34, swap23, shift, swap23, shift]

lemma step (unit : ∀ i, ⟪n i, n i⟫ = 1) (hr : 0 < r) (bad : ¬ Within n r)
    (x y z : E) :
    ∃ (i : J) (v : E) (a b c : ℝ), n i = v + a • x + b • y + c • z ∧
      r ^ 2 ≤ ⟪v, v⟫ ∧ ⟪x, v⟫ = 0 ∧ ⟪y, v⟫ = 0 ∧ ⟪z, v⟫ = 0 ∧
      ∀ u ∈ ({x, y, z} : Set E), ⟪u, u⟫ = 1 → r ^ 2 ≤ 1 - ⟪u, n i⟫ ^ 2 := by
  classical
  let S : Set E := {x, y, z}
  let V := Submodule.span ℝ S
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp [S])
  have dim : finrank ℝ V ≤ 3 := by
    apply (finrank_span_le_card S).trans
    simp only [S, Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have no : ¬ ∀ i, ‖n i - V.starProjection (n i)‖ ≤ r :=
    fun h => bad ⟨V, inferInstance, dim, h⟩
  obtain ⟨i, hi⟩ := not_forall.mp no
  let v := n i - V.starProjection (n i)
  have big : r ≤ ‖v‖ := (lt_of_not_ge hi).le
  have orth (u) (hu : u ∈ S) : ⟪u, v⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.subset_span hu)
  have mem : V.starProjection (n i) ∈ Submodule.span ℝ ({x, y, z} : Set E) :=
    (V.orthogonalProjectionOnto (n i)).property
  obtain ⟨a, p, hp, ha⟩ := Submodule.mem_span_insert.mp mem
  obtain ⟨b, t, ht, hb⟩ := Submodule.mem_span_insert.mp hp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht
  refine ⟨i, v, a, b, c, ?_, ?_, orth x (by simp [S]), orth y (by simp [S]),
    orth z (by simp [S]), fun u hu un => ?_⟩
  · unfold v
    rw [ha, hb, ← hc]
    abel
  · rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ hr.le big _
  let p : V := ⟨⟪u, n i⟫ • u, V.smul_mem _ (Submodule.subset_span hu)⟩
  have low : r ≤ ‖n i - (p : E)‖ := by
    apply big.trans
    unfold v
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ p
  have e := pow_le_pow_left₀ hr.le low 2
  change r ^ 2 ≤ ‖n i - ⟪u, n i⟫ • u‖ ^ 2 at e
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    unit, un, real_inner_comm u (n i)] at e
  linarith

lemma triangular {u v p q : E} {a b c d e f : ℝ}
    (hv : v = y + a • u) (hp : p = z + b • u + c • v)
    (hq : q = w + d • u + e • v + f • p)
    (uy : ⟪u, y⟫ = 0) (uz : ⟪u, z⟫ = 0) (vz : ⟪v, z⟫ = 0)
    (uw : ⟪u, w⟫ = 0) (vw : ⟪v, w⟫ = 0) (pw : ⟪p, w⟫ = 0) :
    gram4 u v p q = ⟪u, u⟫ * ⟪y, y⟫ * ⟪z, z⟫ * ⟪w, w⟫ := by
  have yz : ⟪y, z⟫ = 0 := by
    rwa [hv, inner_add_left, real_inner_smul_left, uz, mul_zero, add_zero] at vz
  have yw : ⟪y, w⟫ = 0 := by
    rwa [hv, inner_add_left, real_inner_smul_left, uw, mul_zero, add_zero] at vw
  have zw : ⟪z, w⟫ = 0 := by
    simpa only [hp, inner_add_left, real_inner_smul_left, uw, vw, mul_zero, add_zero] using pw
  have eq : gram4 p u v w = gram4 z u v w := by
    simpa only [zero_smul, add_zero, hp] using shift_three z u v w b c 0
  rw [hq, swap34, swap23, swap12, shift_three, swap12, swap23, swap34,
    swap23, swap12, eq, swap12, swap23, hv, swap12, shift, swap12]
  simp only [gram4, gram3, uy, uz, uw, yz, yw, zw]
  ring

theorem greedy (unit : ∀ i, ⟪n i, n i⟫ = 1) (hr : 0 < r) (bad : ¬ Within n r) :
    ∃ i j k l, r ^ 6 ≤ gram4 (n i) (n j) (n k) (n l) ∧
      r ^ 2 ≤ 1 - ⟪n i, n j⟫ ^ 2 ∧ r ^ 2 ≤ 1 - ⟪n i, n k⟫ ^ 2 ∧
      r ^ 2 ≤ 1 - ⟪n i, n l⟫ ^ 2 ∧ r ^ 2 ≤ 1 - ⟪n j, n k⟫ ^ 2 ∧
      r ^ 2 ≤ 1 - ⟪n j, n l⟫ ^ 2 ∧ r ^ 2 ≤ 1 - ⟪n k, n l⟫ ^ 2 := by
  obtain ⟨i, _⟩ := step unit hr bad 0 0 0
  obtain ⟨j, y, a, a', a'', hj, ly, uy, _, _, sy⟩ := step unit hr bad (n i) 0 0
  obtain ⟨k, z, b, c, c', hk, lz, uz, vz, _, sz⟩ := step unit hr bad (n i) (n j) 0
  obtain ⟨l, w, d, e, f, hl, lw, uw, vw, pw, sw⟩ := step unit hr bad (n i) (n j) (n k)
  simp only [smul_zero, add_zero] at hj hk
  refine ⟨i, j, k, l, ?_, sy _ (by simp) (unit i), sz _ (by simp) (unit i),
    sw _ (by simp) (unit i), sz _ (by simp) (unit j), sw _ (by simp) (unit j),
    sw _ (by simp) (unit k)⟩
  rw [triangular hj hk hl uy uz vz uw vw pw, unit, one_mul,
    show r ^ 6 = r ^ 2 * r ^ 2 * r ^ 2 by ring]
  exact mul_le_mul (mul_le_mul ly lz (by positivity) real_inner_self_nonneg) lw
    (by positivity) (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)

end CHSH.Quantum.Width
