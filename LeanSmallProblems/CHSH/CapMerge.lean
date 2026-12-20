module

public import LeanSmallProblems.CHSH.SpinThree
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Combining scalar witnesses for an acute family of axes

We only combine two vectors at a time. This avoids introducing a matrix
square root and suffices to prove convexity in squared coordinates.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace CHSH.Quantum.Cap

variable {J I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma closed_down {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : K → J → ℝ) (hc : ∀ j, Continuous fun k => f k j) :
    IsClosed {y : J → ℝ | ∃ k, ∀ j, y j ≤ f k j} := by
  let S := {p : (J → ℝ) × K | ∀ j, p.1 j ≤ f p.2 j}
  have h : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le ((continuous_apply j).comp continuous_fst)
      ((hc j).comp continuous_snd)
  have eq : {y : J → ℝ | ∃ k, ∀ j, y j ≤ f k j} = Prod.fst '' S := by
    ext y
    exact ⟨fun ⟨k,hk⟩ => ⟨(y,k), hk, rfl⟩, fun ⟨p,hp,e⟩ => e ▸ ⟨p.2, hp⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace S h

variable [Fintype J]

lemma separate {S : Set (J → ℝ)} (hc : Convex ℝ S) (hs : IsClosed S)
    (hn : ∀ x : J → ℝ, (∀ j, x j ≤ 0) → x ∈ S) {y : J → ℝ} (bad : y ∉ S) :
    ∃ (a : J → ℝ) (h : ℝ), (∀ j, 0 ≤ a j) ∧ 0 < h ∧
      (∀ x ∈ S, ∑ j, a j * x j ≤ h) ∧ h < ∑ j, a j * y j := by
  classical
  obtain ⟨f,h,hf,hy⟩ := geometric_hahn_banach_closed_point hc hs bad
  have hp := hf 0 (hn _ fun _ => le_rfl)
  rw [map_zero] at hp
  let e := fun i : J => (Pi.single i 1 : J → ℝ)
  have repr (x : J → ℝ) : ∑ j, f (e j) * x j = f x := by
    have eq : ∑ j, x j • e j = x := by
      ext k
      simp [Finset.sum_apply, e, Pi.single_apply]
    conv => rhs; rw [← eq, map_sum]
    simp [map_smul, mul_comm]
  refine ⟨fun i => f (e i), h, fun i => ?_, hp, fun x hx => (repr x).trans_le (hf x hx).le,
    hy.trans_eq (repr y).symm⟩
  by_contra! neg
  have hm : (h / f (e i)) • e i ∈ S := by
    apply hn
    intro j
    simp only [Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    split
    · rw [mul_one]
      exact div_nonpos_of_nonneg_of_nonpos hp.le neg.le
    · simp
  have t := hf _ hm
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ neg.ne] at t
  exact lt_irrefl _ t

lemma pair_cs (a b c d : ℝ) :
    (a*c + b*d)^2 ≤ (a^2 + b^2)*(c^2 + d^2) := by
  nlinarith only [sq_nonneg (a*d-b*c)]

lemma pair_norm (n : J → E) (acute : ∀ i j, 0 ≤ ⟪n i, n j⟫)
    (a u v : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, u i ^ 2 + v i ^ 2 ≤ 1) :
    ‖∑ i, (a i * u i) • n i‖ ^ 2 + ‖∑ i, (a i * v i) • n i‖ ^ 2 ≤
      ‖∑ i, a i • n i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [real_inner_smul_left, real_inner_smul_right]
  have c := (pair_cs (u i) (v i) (u j) (v j)).trans
    ((mul_le_of_le_one_left (by positivity) (hu i)).trans (hu j))
  have d : u i * u j + v i * v j ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left d (mul_nonneg (mul_nonneg (ha i) (ha j)) (acute j i))]


lemma direction (x y : ℝ) :
    ∃ u v : ℝ, u^2 + v^2 ≤ 1 ∧ √(x^2 + y^2) = u*x + v*y := by
  let d := √(x^2 + y^2)
  have e : d^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  by_cases h : d = 0
  · exact ⟨0, 0, by norm_num, by change d = _; simp [h]⟩
  refine ⟨x/d,y/d, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← e, div_self (pow_ne_zero _ h)]
  change d = _
  field_simp
  nlinarith only [e]

lemma support (n : J → E) (acute : ∀ i j, 0 ≤ ⟪n i, n j⟫)
    (a : J → ℝ) (ha : ∀ i, 0 ≤ a i) (x y : E) :
    ∑ i, a i * √(⟪n i,x⟫^2 + ⟪n i,y⟫^2) ≤
      ‖∑ i, a i • n i‖ * √(‖x‖^2 + ‖y‖^2) := by
  choose u v huv he using fun i => direction ⟪n i,x⟫ ⟪n i,y⟫
  let p := ∑ i, (a i * u i) • n i
  let q := ∑ i, (a i * v i) • n i
  have eq : ∑ i, a i * √(⟪n i,x⟫^2 + ⟪n i,y⟫^2) = ⟪p,x⟫ + ⟪q,y⟫ := by
    simp only [he, p, q, sum_inner, real_inner_smul_left, mul_add, Finset.sum_add_distrib,
      mul_assoc]
  rw [eq]
  apply (add_le_add (real_inner_le_norm p x) (real_inner_le_norm q y)).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (pair_cs _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (pair_norm n acute a u v ha huv) (by positivity))

lemma attain (p : E) {R : ℝ} (hr : 0 ≤ R) :
    ∃ v : E, ‖v‖ ≤ R ∧ ⟪p,v⟫ = ‖p‖ * R := by
  by_cases h : p = 0
  · exact ⟨0, by simpa, by simp [h]⟩
  have hn := norm_pos_iff.mpr h
  refine ⟨(R / ‖p‖) • p, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

variable [FiniteDimensional ℝ E]

omit [Fintype J] in
theorem merge [Finite J] (n : J → E) (acute : ∀ i j, 0 ≤ ⟪n i, n j⟫) (x y : E) :
    ∃ z : E, ‖z‖^2 ≤ ‖x‖^2 + ‖y‖^2 ∧
      ∀ i, ⟪n i,x⟫^2 + ⟪n i,y⟫^2 ≤ ⟪n i,z⟫^2 := by
  let _ := Fintype.ofFinite J
  let R := √(‖x‖^2 + ‖y‖^2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  let S := {w : J → ℝ | ∃ v : E, ‖v‖ ≤ R ∧ ∀ j, w j ≤ ⟪n j,v⟫}
  have hs : IsClosed S := by
    let K := Metric.closedBall (0 : E) R
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have h := closed_down (fun v : K => fun j => ⟪n j, v.val⟫)
      (fun _ => continuous_const.inner continuous_subtypeVal)
    simpa only [Subtype.exists, K, Metric.mem_closedBall, dist_zero_right, exists_prop, S] using h
  have hc : Convex ℝ S := by
    rintro u ⟨v,hv,h⟩ w ⟨q,hq,g⟩ a b ha hb e
    refine ⟨a • v + b • q, (Balance.mix_norm ha hb _ _).trans ?_, fun i => ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hv ha, mul_le_mul_of_nonneg_left hq hb]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) ha) (mul_le_mul_of_nonneg_left (g i) hb)
  have hn : ∀ w : J → ℝ, (∀ j, w j ≤ 0) → w ∈ S :=
    fun w hw => ⟨0, by simpa, fun j => by simpa using hw j⟩
  have ok : (fun i => √(⟪n i,x⟫^2 + ⟪n i,y⟫^2)) ∈ S := by
    by_contra bad
    obtain ⟨a,h,ha,_,le,lt⟩ := separate hc hs hn bad
    obtain ⟨v,hv,e⟩ := attain (∑ i, a i • n i) hr
    have g := le (fun i => ⟪n i,v⟫) ⟨v,hv,fun _ => le_rfl⟩
    simp only [sum_inner, real_inner_smul_left] at e
    rw [e] at g
    exact lt.not_ge ((support n acute a ha x y).trans g)
  obtain ⟨z,hz,h⟩ := ok
  refine ⟨z, (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (Real.sq_sqrt (by positivity)), ?_⟩
  intro i
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
  rwa [Real.sq_sqrt (by positivity)] at hh

end CHSH.Quantum.Cap
