module

public import LeanSmallProblems.CHSH.SharedEnergy

/-! # Local sign patterns with one common classical marginal polytope

A tag may depend on the seed, the active receiver and its local input.
Only the tag distribution needs to be coupled across different inputs.
The response vectors are stored separately for each local tag.
-/

@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Blocks
open Parity
open scoped RealInnerProductSpace

variable {I J Y A E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A local encoding, up to a sign absorbed by the partner. -/
structure Encoding (s : I → J → Y) (A : Type*) [Fintype J] [DecidableEq J] where
  tag : J → (J → Y → Bool) → Y → A
  gauge : J → (J → Y → Bool) → Y → ℝ
  coeff : J → I → A → ℝ
  unit : ∀ k d y, |gauge k d y| = 1
  factor : ∀ k d i, coeff k i (tag k d (s i k)) * gauge k d (s i k) =
    chi (base k d (s i))

variable {s : I → J → Y} (M : Encoding s A) [Fintype A] [DecidableEq A]

abbrev Slots (J Y A V : Type*) := J → Y → A → V

def flags (k : J) (d : J → Y → Bool) : Slots J Y A ℝ :=
  fun j y a => if j = k then (if a = M.tag k d y then 1 else 0) else 0

def Marginals (D : Set J) : Set (Slots J Y A ℝ) :=
  convexHull ℝ {q | ∃ k ∈ D, ∃ d, q = flags M k d}

def readRows (m : Slots J Y A E) (i : I) : E :=
  ∑ k, ∑ a, M.coeff k i a • m k (s i k) a

def Certificate (D : Set J) (X : I → E) : Prop :=
  ∃ q ∈ Marginals M D, ∃ m : Slots J Y A E,
    (∀ k y a, ‖m k y a‖ ≤ q k y a) ∧ readRows M m = X

def weighted (q : Slots J Y A ℝ) (v : Slots J Y A E) : Slots J Y A E :=
  fun k y a => q k y a • v k y a

lemma read_flags (k : J) (d : J → Y → Bool) (v : Slots J Y A E) (i : I) :
    readRows M (weighted (flags M k d) v) i =
      M.coeff k i (M.tag k d (s i k)) • v k (s i k) (M.tag k d (s i k)) := by
  simp [readRows,weighted,flags,ite_smul,smul_ite,Finset.sum_ite_irrel]

omit [DecidableEq A] in
lemma read_mix (m n : Slots J Y A E) (a b : ℝ) :
    readRows M (a • m + b • n) = a • readRows M m + b • readRows M n := by
  ext i
  simp only [readRows,Pi.add_apply,Pi.smul_apply,smul_add,Finset.sum_add_distrib,
    Finset.smul_sum]
  simp only [smul_comm _ a,smul_comm _ b]

variable {D : Set J} {X : I → E}

theorem necessary {W : Table J Y E} (h : W ∈ K D) :
    Certificate M D (W ∘ s) := by
  refine convexHull_min (t := {U : Table J Y E | Certificate M D (U ∘ s)}) ?_ ?_ h
  · rintro _ ⟨k,hk,d,u,hu,rfl⟩
    let v : Slots J Y A E := fun j y _ => M.gauge j d y • u y
    refine ⟨flags M k d,subset_convexHull ℝ _ ⟨k,hk,d,rfl⟩,
      weighted (flags M k d) v,?_,?_⟩
    · intro j y a
      have hv : ‖v j y a‖ ≤ 1 := by
        simpa [v,norm_smul,Real.norm_eq_abs,M.unit] using hu y
      unfold weighted flags
      split_ifs <;> simp [hv]
    · funext i
      rw [read_flags]
      simp only [v,smul_smul,M.factor,Function.comp_apply,atom]
  · rintro U ⟨q,hq,m,hm,em⟩ V ⟨r,hr,n,hn,en⟩ a b ha hb hab
    refine ⟨_,convex_convexHull ℝ _ hq hr ha hb hab,a • m + b • n,?_,?_⟩
    · intro k y c
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
        abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left (hm k y c) ha)
        (mul_le_mul_of_nonneg_left (hn k y c) hb)
    · rw [read_mix,em,en]
      rfl

/-- Hold all normalized responses fixed while decomposing the scalar marginals. -/
theorem lift_marginals {q : Slots J Y A ℝ} (hq : q ∈ Marginals M D)
    (v : Slots J Y A E) (hv : ∀ k y a, ‖v k y a‖ ≤ 1) :
    ∃ W ∈ K D, W ∘ s = readRows M (weighted q v) := by
  refine convexHull_min (t := {r | ∃ W ∈ K D, W ∘ s = readRows M (weighted r v)}) ?_ ?_ hq
  · rintro _ ⟨k,hk,d,rfl⟩
    let u := fun y => M.gauge k d y • v k y (M.tag k d y)
    refine ⟨atom k d u,subset_convexHull ℝ _ ⟨k,hk,d,u,?_,rfl⟩,?_⟩
    · intro y
      simpa [u,norm_smul,Real.norm_eq_abs,M.unit] using hv k y (M.tag k d y)
    · funext i
      rw [read_flags,Function.comp_apply,atom,← M.factor]
      have eq : M.gauge k d (s i k) * M.gauge k d (s i k) = 1 := by
        rw [← sq,← sq_abs,M.unit,one_pow]
      simp only [u,smul_smul,mul_assoc,eq,mul_one]
  · rintro p ⟨U,hU,eU⟩ r ⟨V,hV,eV⟩ a b ha hb hab
    refine ⟨_,convex_convexHull ℝ _ hU hV ha hb hab,?_⟩
    have eq : weighted (a • p + b • r) v = a • weighted p v + b • weighted r v := by
      funext k y c
      simp [weighted,add_smul,smul_smul]
    rw [eq,read_mix,← eU,← eV]
    rfl

theorem certificate_iff :
    Certificate M D X ↔ ∃ W ∈ K D, W ∘ s = X := by
  constructor
  · rintro ⟨q,hq,m,hm,rfl⟩
    choose v hv ev using fun k y a => Energy.rescale
      ((norm_nonneg _).trans (hm k y a)) zero_le_one (by simpa using hm k y a :
        ‖m k y a‖ ≤ q k y a * 1)
    have eq : weighted q v = m := funext fun k => funext fun y => funext fun a => ev k y a
    exact eq ▸ lift_marginals M hq v hv
  · rintro ⟨W,hW,rfl⟩
    exact necessary M hW

/-- Per-row total variation against one physical finite-seed strategy. -/
def FitsRows (D : Set J) (s : I → J → Y) (X : I → E) (δ : I → ℝ) :=
  ∃ P ∈ Physical (E := E) (Y := Y) D, ∀ i x, ‖x‖ = 1 →
    Parity.dist (target (fun _ => X i) (s i) x) (P (s i) x) ≤ δ i

variable [Nonempty Y] [FiniteDimensional ℝ E]

theorem fits_iff {δ : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    FitsRows D s X δ ↔
      ∃ U : I → E, Certificate M D U ∧ ∀ i, ‖X i - U i‖ ≤ 2 * δ i := by
  unfold FitsRows
  rw [physical_eq]
  constructor
  · rintro ⟨P,hP,h⟩
    obtain ⟨W,hW,he⟩ := Parity.extract hP
    refine ⟨W ∘ s,necessary M hW,fun i => ?_⟩
    change ‖X i - W (s i)‖ ≤ 2 * δ i
    by_cases hz : X i - W (s i) = 0
    · rw [hz,norm_zero]
      exact mul_nonneg (by norm_num) (hδ i)
    have hn := norm_pos_iff.mpr hz
    let x := ‖X i - W (s i)‖⁻¹ • (X i - W (s i))
    have hx : ‖x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have h1 := moment_dist (target (fun _ => X i) (s i) x) (P (s i) x)
    rw [target_moment,he,← inner_sub_right,show ⟪x, X i - W (s i)⟫ = ‖X i - W (s i)‖ by
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp,abs_of_pos hn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h i x hx) (by norm_num))
  · rintro ⟨U,hU,h⟩
    obtain ⟨W,hW,rfl⟩ := (certificate_iff M).mp hU
    refine ⟨target W,synthesize hW,fun i x hx => ?_⟩
    rw [target_dist]
    have b := abs_real_inner_le_norm x (X i - W (s i))
    rw [hx,one_mul] at b
    have c : ‖X i - W (s i)‖ ≤ 2 * δ i := h i
    linarith

theorem exact_iff :
    (∃ P ∈ Physical (E := E) (Y := Y) D, ∀ i x, ‖x‖ = 1 →
      P (s i) x = target (fun _ => X i) (s i) x) ↔ Certificate M D X := by
  constructor
  · rintro ⟨P,hP,h⟩
    have fit : FitsRows D s X (fun _ => 0) := by
      refine ⟨P,hP,fun i x hx => ?_⟩
      rw [h i x hx,target_dist]
      simp
    obtain ⟨U,hU,e⟩ := (fits_iff M (fun _ => le_rfl)).mp fit
    have eq : X = U := by funext i; simpa [sub_eq_zero] using e i
    exact eq.symm ▸ hU
  · intro h
    obtain ⟨W,hW,rfl⟩ := (certificate_iff M).mp h
    exact ⟨target W,physical_exact_iff.mpr hW,fun _ _ _ => rfl⟩

section Relative

/-- Use the spectator sign of a reference profile as the gauge.
Choosing a row of the block makes its bit constant. -/
def relative (s : I → J → Y) (ref : J → Y → J → Y) : Encoding s (I → Bool) where
  gauge k d y := chi (base k d (ref k y))
  tag k d y i := by
    classical
    exact decide (s i k = y ∧ chi (base k d (s i)) ≠ chi (base k d (ref k y)))
  coeff _ i a := Parity.sign (a i)
  unit := by simp
  factor := by
    intro k d i
    have h : chi (base k d (s i)) = chi (base k d (ref k (s i k))) ∨
        chi (base k d (s i)) = -chi (base k d (ref k (s i k))) := by
      apply eq_or_eq_neg_of_sq_eq_sq
      rw [sq,sq,chi_mul,chi_mul]
    by_cases e : chi (base k d (s i)) = chi (base k d (ref k (s i k)))
    · simp [e,Parity.sign]
    · simpa [e,Parity.sign] using (h.resolve_left e).symm

/-- No assumption on coincidences of settings or dependencies of the signs. -/
theorem relative_iff [Fintype I] [DecidableEq I] (ref : J → Y → J → Y)
    {δ : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    FitsRows D s X δ ↔
      ∃ U : I → E, Certificate (relative s ref) D U ∧ ∀ i, ‖X i - U i‖ ≤ 2 * δ i :=
  fits_iff _ hδ

end Relative
end CHSH.Quantum.Shared.Blocks
