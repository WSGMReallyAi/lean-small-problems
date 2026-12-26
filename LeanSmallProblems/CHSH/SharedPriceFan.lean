module
public import LeanSmallProblems.CHSH.SharedChambers

/-! # One finite price fan for arbitrary simultaneous lifts -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Unified

variable {I J : Type*} [Fintype I]

/-- Equality version of the alternative, with unrestricted separating vectors. -/
theorem equality_iff (A : J → I → ℝ) (s : Finset J) (b : I → ℝ) :
    (∃ x : J → ℝ, 0 ≤ x ∧ b = ∑ j ∈ s, x j • A j) ↔
      ∀ w : I → ℝ, (∀ j ∈ s, w ⬝ᵥ A j ≤ 0) → w ⬝ᵥ b ≤ 0 := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩ w hw
    rw [dotProduct_sum]
    refine sum_nonpos fun j hj => ?_
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hx j) (hw j hj)
  · intro h
    let T := (univ.image fun i : I => Pi.single i (1 : ℝ)) ∪
      (univ.image fun i : I => Pi.single i (-1 : ℝ))
    have eq (a : I → ℝ) : Pass T a ↔ a = 0 := by
      simp only [T, Pass, forall_mem_union, forall_mem_image, mem_univ, true_implies,
        single_dotProduct, one_mul, neg_one_mul, neg_nonpos]
      exact ⟨fun ⟨h₁, h₂⟩ => le_antisymm h₁ h₂, by rintro rfl; simp⟩
    obtain ⟨U, hu, hb⟩ := eliminate A s T (fun _ => True) (by simp) (by simp)
    have ok : Pass U b := fun w hw => h w (hu w hw).2
    simpa only [eq, sub_eq_zero] using (hb b).mp ok

/-- A second application of the alternative gives actual finite generation,
not just a separating list. No norm or nondegeneracy assumption is used. -/
theorem finite_generators (s : Finset (I → ℝ)) :
    ∃ U : Finset (I → ℝ), U.Nonempty ∧ (∀ w ∈ U, 0 ≤ w ∧ Pass s w) ∧
      ∀ b : I → ℝ, 0 ≤ b → Pass s b →
        ∃ x : (I → ℝ) → ℝ, 0 ≤ x ∧ b = ∑ w ∈ U, x w • w := by
  classical
  obtain ⟨U, hu, hU⟩ := finite_prices id s
  refine ⟨insert 0 U, insert_nonempty _ _, ?_, ?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | h
    · simp [Pass]
    exact ⟨(hu w h).1, fun v hv => by rw [dotProduct_comm]; exact (hu w h).2 v hv⟩
  · intro b hb hp
    apply (equality_iff id (insert 0 U) b).mpr
    intro a ha
    have ok : Pass U a := fun w hw => by
      rw [dotProduct_comm]
      exact ha w (mem_insert_of_mem hw)
    obtain ⟨x, hx, he⟩ := (hU a).mp ok
    exact (feasible_iff id s a).mp ⟨x, hx, he⟩ b hb (fun w hw => by
      rw [dotProduct_comm]; exact hp w hw) |>.trans' (dotProduct_comm a b).le

variable [Finite J] {B : Type*}

/-- Evaluate a linear form on a finite price space by its coordinates. -/
theorem dot_pullback [Fintype B] (L : (B → ℝ) →ₗ[ℝ] (I → ℝ)) (v : I → ℝ) :
    ∃ w : B → ℝ, ∀ b, w ⬝ᵥ b = v ⬝ᵥ L b := by
  classical
  let E : B → B → ℝ := fun i : B => Pi.single i (1 : ℝ)
  refine ⟨fun i => v ⬝ᵥ L (E i), fun b => ?_⟩
  have h : (∑ i, b i • E i) = b := by
    ext i
    simp [Finset.sum_apply, E, Pi.single_apply, mul_ite]
  have hL : L b = ∑ i, b i • L (E i) := (congrArg L h).symm.trans (by simp)
  rw [hL, dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_smul, smul_eq_mul, mul_comm]

omit [Fintype I] in
/-- Decompose each nonnegative right hand side into rays of one finite
list so that every lift can be split along exactly the same coefficients. -/
theorem price_fan [Finite I] [Finite B] (A : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (L : (B → ℝ) →ₗ[ℝ] (I → ℝ)) :
    ∃ R : Finset (B → ℝ), 0 ∈ R ∧ (∀ w ∈ R, 0 ≤ w) ∧
      ∀ b : B → ℝ, 0 ≤ b → ∃ S : Finset (B → ℝ), S ⊆ R ∧ S.Nonempty ∧
        ∃ c : ↥S → ℝ, 0 ≤ c ∧ b = ∑ w, c w • w.val ∧
          CommonSupport A (fun w => c w • L w.val) := by
  classical
  let := Fintype.ofFinite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite B
  choose g hg using dot_pullback L
  choose U hU using support_prices A
  let T := (univ.biUnion U).image g
  choose G hG hpos hgen using (finite_generators (I := B))
  refine ⟨insert 0 (T.powerset.biUnion G), mem_insert_self _ _, ?_, ?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | h
    · exact le_rfl
    obtain ⟨s, _, hs⟩ := mem_biUnion.mp h
    exact (hpos s w hs).1
  · intro b hb
    let s := T.filter fun v => v ⬝ᵥ b ≤ 0
    obtain ⟨x, hx, he⟩ := hgen s b hb (fun w hw => (mem_filter.mp hw).2)
    have eq : b = ∑ w : ↥(G s), x w.val • w.val := by
      rw [he]
      exact (Finset.sum_attach (G s) (fun w => x w • w)).symm
    refine ⟨G s, fun w hw => mem_insert_of_mem (mem_biUnion.mpr
      ⟨s, mem_powerset.mpr (filter_subset _ _), hw⟩), hG s,
      fun w => x w.val, fun w => hx w.val, eq, ?_⟩
    intro r hr w
    apply (hU r _).mp
    intro a ha
    have h1 : g a ∈ T := mem_image.mpr ⟨a, mem_biUnion.mpr ⟨r, mem_univ _, ha⟩, rfl⟩
    have e : L b = ∑ w : ↥(G s), x w.val • L w.val :=
      (congrArg L eq).trans (by simp)
    rw [← e] at hr
    have h2 : g a ∈ s := mem_filter.mpr ⟨h1, by rw [hg]; exact (hU _ _).mpr hr a ha⟩
    rw [dotProduct_smul, smul_eq_mul, ← hg]
    exact mul_nonpos_of_nonneg_of_nonpos (hx w.val) ((hpos s w.val w.property).2 (g a) h2)

/-- Linear tests of an arbitrary *family* of lifts with a common price.
The number of labels and the linear forms are not part of the menu. -/
def TestLifts {K : Type*} [Fintype K] (A : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (L : (B → ℝ) →ₗ[ℝ] (I → ℝ)) (p : K → (J → ℝ) →ₗ[ℝ] ℝ)
    (f : (B → ℝ) →ₗ[ℝ] ℝ) (b : B → ℝ) : Prop :=
  ∀ x : K → J → ℝ, (∀ k, 0 ≤ x k ∧ A (x k) = L b) → (∑ k, p k (x k)) ≤ f b

universe v

omit [Fintype I] in
/-- Uniform finite reduction, also valid for unbounded fibres.
Testing the zero price separately deals with their recession directions. -/
theorem finite_test_lifts [Finite I] [Finite B] (A : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (L : (B → ℝ) →ₗ[ℝ] (I → ℝ)) :
    ∃ R : Finset (B → ℝ), (∀ r ∈ R, 0 ≤ r) ∧
      ∀ {K : Type v} [Fintype K] (p : K → (J → ℝ) →ₗ[ℝ] ℝ)
        (f : (B → ℝ) →ₗ[ℝ] ℝ),
        (∀ b : B → ℝ, 0 ≤ b → TestLifts A L p f b) ↔
          (∀ r ∈ R, TestLifts A L p f r) := by
  obtain ⟨R, h0, hpos, h⟩ := price_fan A L
  refine ⟨R, hpos, ?_⟩
  intro K _ p f
  refine ⟨fun ht r hr => ht r (hpos r hr), ?_⟩
  intro ht b hb x hx
  obtain ⟨S, hs, hne, c, hc, eq, hcs⟩ := h b hb
  let : Nonempty ↥S := hne.to_subtype
  have e : L b = ∑ r : ↥S, c r • L r.val := (congrArg L eq).trans (by simp)
  choose y hy he using fun k =>
    exact_split_iff.mp hcs (x k) (hx k).1 ((hx k).2.trans e)
  have key (r : ↥S) : (∑ k, p k (y k r)) ≤ f (c r • r.val) := by
    rcases (show 0 ≤ c r from hc r).eq_or_lt with hr | hr
    · rw [← hr, zero_smul]
      exact ht 0 h0 (fun k => y k r) fun k =>
        ⟨(hy k r).1, by simpa only [← hr, zero_smul, map_zero] using (hy k r).2⟩
    · have h' := ht r.val (hs r.property) (fun k => (c r)⁻¹ • y k r) fun k =>
        ⟨smul_nonneg (by positivity) (hy k r).1, by
          rw [map_smul, (hy k r).2, inv_smul_smul₀ hr.ne']⟩
      simp only [map_smul, smul_eq_mul, ← mul_sum] at h'
      rw [map_smul, smul_eq_mul]
      exact (inv_mul_le_iff₀ hr).mp h'
  calc
    _ = ∑ k, ∑ r, p k (y k r) := by
      apply sum_congr rfl
      intro k _
      rw [← map_sum, he]
    _ = ∑ r, ∑ k, p k (y k r) := sum_comm
    _ ≤ ∑ r, f (c r • r.val) := sum_le_sum fun r _ => key r
    _ = f b := by rw [← map_sum, ← eq]

end CHSH.Quantum.Shared.Unified
