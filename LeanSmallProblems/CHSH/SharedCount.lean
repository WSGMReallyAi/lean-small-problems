module
public import LeanSmallProblems.CHSH.SharedCover

/-! # Arbitrary rows, admissible owner assignments and finite obstructions

An arbitrary set of allowed owner maps can enforce a list, per-owner caps or
a bound on distinct owners. No regularity in the input labels is required.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Cover
open Parity Set
open scoped RealInnerProductSpace

variable {A I J Y E : Type*} [Fintype A] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Menu (s : I → J → Y) (L : Set (A → J)) : Set (I → E) :=
  {W | ∃ k ∈ L, ∃ d, W ∈ Hull s k d}

def Budget (s : I → J → Y) (L : Set (A → J)) (X : I → E) (δ : I → ℝ) :=
  ∃ W ∈ Menu s L, ∀ i, ‖X i - W i‖ ≤ 2 * δ i

def Owners (D : Set J) (n : ℕ) : Set (Fin n → J) := {k | ∀ a, k a ∈ D}

def MinCostLE (D : Set J) (n : ℕ) (s : I → J → Y) (X : I → E) (δ : I → ℝ) :=
  Budget s (Owners D n) X δ

variable {s : I → J → Y} {L : Set (A → J)} {X : I → E} {δ : I → ℝ}
  {k : A → J} {d : Signs A J Y}

lemma lift_table {D : Set J} (hk : ∀ a, k a ∈ D) {W : I → E} (h : W ∈ Hull s k d) :
    ∃ T ∈ K D, T ∘ s = W := by
  obtain ⟨p,hp,u,hu,rfl⟩ := h
  let T := fun a => atom (k a) (d a) (u a)
  refine ⟨∑ a, p a • T a, (convex_convexHull ℝ _).sum_mem (fun i _ => hp.1 i) hp.2
    (fun i _ => subset_convexHull ℝ _ ⟨k i,hk i,d i,u i,hu i,rfl⟩),?_⟩
  funext i
  simp only [T,mix,entry,Function.comp_apply,Finset.sum_apply,Pi.smul_apply]

variable [FiniteDimensional ℝ E]

theorem dual :
    Budget s L X δ ↔ ∃ k ∈ L, ∃ d, Hits s k d X δ := by
  constructor
  · rintro ⟨W,⟨k,hk,d,hW⟩,e⟩
    exact ⟨k,hk,d,hits_of_fits ⟨W,hW,e⟩⟩
  · rintro ⟨k,hk,d,h⟩
    obtain ⟨W,hW,e⟩ := fits_iff_hits.mpr h
    exact ⟨W,⟨k,hk,d,hW⟩,e⟩

theorem menu_compact (s : I → J → Y) (L : Set (A → J)) :
    IsCompact (Menu (E := E) s L) := by
  classical
  have eq : Menu (E := E) s L = ⋃ k : L, {W | ∃ d, W ∈ Hull s k.val d} := by
    ext W
    simp [Menu]
  rw [eq]
  apply isCompact_iUnion
  intro k
  let g := fun z : Signs A J Y × (A → ℝ) × Resp A Y E => mix s k.val z.1 z.2.1 z.2.2
  have e : {W : I → E | ∃ d, W ∈ Hull s k.val d} =
      g '' (univ ×ˢ Weights A ×ˢ {u | Unit u}) := by
    ext W
    constructor
    · rintro ⟨d,p,hp,u,hu,rfl⟩
      exact ⟨(d,p,u),⟨mem_univ _,hp,hu⟩,rfl⟩
    · rintro ⟨⟨d,p,u⟩,⟨_,hp,hu⟩,rfl⟩
      exact ⟨d,p,hp,u,hu,rfl⟩
  rw [e]
  refine (isCompact_univ.prod (weights_compact.prod unit_compact)).image ?_
  unfold g mix
  apply continuous_finsetSum
  intro a _
  have chiCont (i : I) : Continuous (fun z : Signs A J Y × (A → ℝ) × Resp A Y E =>
      chi (base (k.val a) (z.1 a) (s i))) := by
    unfold chi
    apply continuous_finsetProd
    intro j _
    have b : Continuous (fun z : Signs A J Y × (A → ℝ) × Resp A Y E =>
        base (k.val a) (z.1 a) (s i) j) := by
      by_cases h : j = k.val a
      · simp [base,h,continuous_const]
      · simp only [base,ite_eq_right h]
        fun_prop
    exact (continuous_of_discreteTopology (f := Parity.sign)).comp b
  apply continuous_pi
  intro i
  simp only [Pi.smul_apply,entry,atom]
  specialize chiCont i
  fun_prop

omit [FiniteDimensional ℝ E] in
lemma restrict_menu {W : I → E} (h : W ∈ Menu s L) {B : Type*} (r : B → I) :
    W ∘ r ∈ Menu (s ∘ r) L := by
  obtain ⟨k,hk,d,p,hp,u,hu,rfl⟩ := h
  refine ⟨k,hk,d,p,hp,u,hu,?_⟩
  funext i
  simp only [mix,entry,Function.comp_apply,Finset.sum_apply,Pi.smul_apply]

omit [FiniteDimensional ℝ E] in
lemma extend_menu {B : Type*} (r : B → I) {V : B → E} (h : V ∈ Menu (s ∘ r) L) :
    ∃ W ∈ Menu s L, W ∘ r = V := by
  obtain ⟨k,hk,d,p,hp,u,hu,rfl⟩ := h
  refine ⟨mix s k d p u,⟨k,hk,d,p,hp,u,hu,rfl⟩,?_⟩
  funext i
  simp only [mix,entry,Function.comp_apply,Finset.sum_apply,Pi.smul_apply]

/-- The owner map and bit functions can all vary with the finite restriction. -/
theorem finite_iff :
    Budget s L X δ ↔ ∀ F : Finset I,
      Budget (fun i : ↥F => s i) L (fun i => X i) (fun i => δ i) := by
  constructor
  · rintro ⟨W,hW,e⟩ F
    exact ⟨_,restrict_menu hW (fun i : ↥F => i.val),fun i => e i⟩
  · intro h
    let C := fun i => {W : I → E | ‖X i - W i‖ ≤ 2 * δ i}
    have closed (i : I) : IsClosed (C i) :=
      isClosed_le (by fun_prop) continuous_const
    have localFit (F : Finset I) : (Menu s L ∩ ⋂ i ∈ F, C i).Nonempty := by
      obtain ⟨V,hV,e⟩ := h F
      obtain ⟨W,hW,rfl⟩ := extend_menu (s := s) (fun i : ↥F => i.val) hV
      exact ⟨W,hW,mem_iInter₂.mpr (fun i hi => e ⟨i,hi⟩)⟩
    obtain ⟨W,hW,e⟩ := (menu_compact s L).inter_iInter_nonempty C closed localFit
    exact ⟨W,hW,mem_iInter.mp e⟩

/-- Equivalently use finite-dimensional linear tests on every finite set of rows. -/
theorem finite_hits_iff :
    Budget s L X δ ↔ ∀ F : Finset I, ∃ k ∈ L, ∃ d,
      Hits (fun i : ↥F => s i) k d (fun i => X i) (fun i => δ i) := by
  rw [finite_iff]
  exact forall_congr' (fun _ => dual)

theorem physical [Nonempty Y] {D : Set J} {n : ℕ} (h : MinCostLE D n s X δ) :
    ∃ T ∈ K D, target T ∈ Physical D ∧ ∀ i x, ‖x‖ = 1 →
      Parity.dist (target (fun _ => X i) (s i) x) (target T (s i) x) ≤ δ i := by
  obtain ⟨W,⟨k,hk,d,hW⟩,e⟩ := h
  obtain ⟨T,hT,rfl⟩ := lift_table hk hW
  refine ⟨T,hT,physical_exact_iff.mpr hT,fun i x hx => ?_⟩
  rw [target_dist]
  have a := abs_real_inner_le_norm x (X i - T (s i))
  rw [hx,one_mul] at a
  have b : ‖X i - T (s i)‖ ≤ 2 * δ i := e i
  linarith

end CHSH.Quantum.Shared.Cover
