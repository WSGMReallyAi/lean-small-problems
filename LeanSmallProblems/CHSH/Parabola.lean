module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # A common quadratic witness from all finite mixtures -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Parabola

open scoped RealInnerProductSpace
open InnerProductSpace Set
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A test on every finite probability law. The label type, the space and the
tested laws need not use the same universe. There is no boundedness hypothesis. -/
def Tests (x : I → H) (y : I → ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (u : J → I) (w : J → ℝ),
    (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 →
    (∑ j, w j * y (u j)) ≤ ⟪∑ j, w j • x (u j), ∑ j, w j • x (u j)⟫

def Witness (x : I → H) (y : I → ℝ) (h : H) :=
  ∀ i, y i ≤ 2 * ⟪h, x i⟫ - ⟪h, h⟫

variable {x : I → H} {y : I → ℝ} {h : H}

theorem Witness.sum (hw : Witness x y h) {J : Type*} [Fintype J]
    (u : J → I) (w : J → ℝ) (p : ∀ j, 0 ≤ w j) (q : ∑ j, w j = 1) :
    (∑ j, w j * y (u j)) ≤ ⟪∑ j, w j • x (u j), ∑ j, w j • x (u j)⟫ := by
  let a := ∑ j, w j • x (u j)
  have e : 0 ≤ ⟪h - a, h - a⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_comm h a] at e
  calc
    _ ≤ ∑ j, w j * (2 * ⟪h, x (u j)⟫ - ⟪h, h⟫) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw _) (p _)
    _ = 2 * ⟪h, a⟫ - ⟪h, h⟫ := by
      simp only [a, mul_sub, sum_sub_distrib, ← sum_mul, q, one_mul, inner_sum,
        real_inner_smul_right, mul_sum, mul_left_comm (w _) (2:ℝ)]
    _ ≤ ⟪a, a⟫ := by linarith only [e]

def above (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Set (H × ℝ) :=
  {z | ⟪z.1, z.1⟫ < z.2}

theorem above_convex : Convex ℝ (above H) := by
  rintro ⟨u, r⟩ hu ⟨v, s⟩ hv a b ha hb hab
  change ⟪u, u⟫ < r at hu
  change ⟪v, v⟫ < s at hv
  change ⟪a • u + b • v, a • u + b • v⟫ < a * r + b * s
  have d := mul_nonneg (mul_nonneg ha hb)
    (show 0 ≤ ⟪u - v, u - v⟫ from real_inner_self_nonneg)
  have e : a * ⟪u, u⟫ + b * ⟪v, v⟫ < a * r + b * s := by
    rcases ha.eq_or_lt with h|h
    · rw [← h, zero_add] at hab
      simpa only [← h, hab, zero_mul, one_mul, zero_add]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu h)
      (mul_le_mul_of_nonneg_left hv.le hb)
  apply lt_of_le_of_lt _ e
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u v] at d ⊢
  linarith only [d, congrArg (fun t => t * (a * ⟪u, u⟫ + b * ⟪v, v⟫)) hab]

theorem Tests.disjoint (hq : Tests x y) :
    Disjoint (above H) (convexHull ℝ (range fun i => (x i, y i))) := by
  apply Set.disjoint_left.mpr
  intro z h hz
  obtain ⟨J, F, w, s, p, q, r, t⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose u hu using r
  subst z
  simp only [above, mem_ofPred_eq, Prod.fst_sum, Prod.snd_sum, ← hu, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  exact (hq J u w p q).not_gt h

theorem Tests.exists_witness [CompleteSpace H] (hq : Tests x y) : ∃ h, Witness x y h := by
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨0, fun i => isEmptyElim i⟩
  | inr e =>
    obtain ⟨f, c, lo, hi⟩ := geometric_hahn_banach_open above_convex
      (isOpen_lt (by fun_prop) (by fun_prop)) (convex_convexHull _ _) hq.disjoint
    have hf (i) : c ≤ f (x i, y i) := hi _ (subset_convexHull _ _ (mem_range_self i))
    let a := -f (0, 1)
    let b := (toDual ℝ H).symm (f.comp (ContinuousLinearMap.inl ℝ H ℝ))
    have law (z : H) (r : ℝ) : f (z, r) = ⟪b, z⟫ - r * a := by
      have bx : ⟪b, z⟫ = f (z, 0) := by
        rw [← toDual_apply_apply]
        simp only [b, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply]
      have ls := map_add f (z, 0) (r • ((0, 1) : H × ℝ))
      rw [map_smul] at ls
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk,
        add_zero, zero_add] at ls
      rw [ls, bx]
      dsimp only [a]
      ring
    have ha : 0 < a := by
      obtain ⟨i⟩ := e
      let r := max ⟪x i, x i⟫ (y i) + 1
      have h₁ : ⟪x i, x i⟫ < r := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
      have h₂ : y i < r := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
      have d := lt_of_lt_of_le (lo (x i, r) h₁) (hf i)
      rw [law, law] at d
      exact pos_of_mul_pos_right (a := r - y i) (by linarith only [d]) (sub_nonneg.mpr h₂.le)
    let d := (2 * a)⁻¹ • b
    have b_eq : b = (2 * a) • d := (smul_inv_smul₀ (by positivity) b).symm
    have sup : f (d, ⟪d, d⟫) ≤ c := by
      have h : Ioi ⟪d, d⟫ ⊆ {r : ℝ | f (d, r) ≤ c} := fun r hr => (lo (d, r) hr).le
      exact closure_minimal h (isClosed_le (by fun_prop) continuous_const)
        (by rw [closure_Ioi]; exact le_rfl : ⟪d, d⟫ ∈ closure (Ioi ⟪d, d⟫))
    refine ⟨d, fun i => ?_⟩
    have h := sup.trans (hf i)
    rw [law, law, b_eq] at h
    simp only [real_inner_smul_left] at h
    apply le_of_mul_le_mul_left _ ha
    linarith only [h]

theorem criterion [CompleteSpace H] :
    Tests x y ↔ ∃ h, Witness x y h :=
  ⟨Tests.exists_witness, fun ⟨_, w⟩ _ _ u p => w.sum u p⟩

end CHSH.Parabola
