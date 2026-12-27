module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Recording the columns that land in a subspace after permuting the rows

A fixed set of row coordinates separates the points of the subspace. For each
permutation, a small set of original column indices determines which columns
land there. Both sets have size at most the dimension of the subspace.
-/

@[expose] public section
noncomputable section
namespace HomSpanRecord
open Module Submodule Finset

variable {R C K : Type*} [Field K]

/-- Choose indices of vectors spanning the part of a family that lies in a
finite-dimensional subspace. The index set itself need not be finite. -/
theorem small_indices {V : Type*} [AddCommGroup V] [Module K V]
    (f : C → V) (L : Submodule K V) [FiniteDimensional K L] :
    ∃ B : Finset C, B.card ≤ finrank K L ∧
      ∀ j, f j ∈ L ↔ f j ∈ span K (f '' (B : Set C)) := by
  classical
  let S := Set.range f ∩ (L : Set V)
  have le : span K S ≤ L := span_le.mpr fun _ h => h.2
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨g,mem,gen,_⟩ := exists_fun_fin_finrank_span_eq K S
  choose p hp using fun i => (mem i).1
  refine ⟨univ.image p, card_image_le.trans ?_, ?_⟩
  · simpa using Submodule.finrank_mono le
  · have eq : f '' (↑(univ.image p) : Set C) = Set.range g := by
      ext x
      simp [hp]
    rw [eq,gen]
    exact fun j => ⟨fun h => subset_span ⟨Set.mem_range_self _,h⟩,fun h => le h⟩

/-- Restriction to these rows is injective on the subspace. -/
def Separates (L : Submodule K (R → K)) (I : Finset R) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, Set.EqOn x y I → x = y

theorem Separates.finrank_le {L : Submodule K (R → K)} {I : Finset R}
    (sep : Separates L I) : finrank K L ≤ I.card := by
  let p : L →ₗ[K] (I → K) := LinearMap.pi fun i => (LinearMap.proj i.val).comp L.subtype
  have inj : Function.Injective p := by
    intro x y h
    exact Subtype.ext (sep x x.property y y.property fun i hi => congrFun h ⟨i,hi⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem exists_rows (L : Submodule K (R → K)) [FiniteDimensional K L] :
    ∃ I : Finset R, I.card = finrank K L ∧ Separates L I := by
  let e : R → Dual K L := fun i => (LinearMap.proj i).comp L.subtype
  obtain ⟨I,size,gen⟩ := small_indices e (⊤ : Submodule K (Dual K L))
  suffices h : Separates L I from
    ⟨I,le_antisymm (by simpa [Subspace.dual_finrank_eq] using size) h.finrank_le,h⟩
  intro x hx y hy same
  let d : L := ⟨x,hx⟩ - (⟨y,hy⟩ : L)
  have van : span K (e '' (I : Set R)) ≤ LinearMap.ker (LinearMap.applyₗ (R := K) (M₂ := K) d) := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact sub_eq_zero.mpr (same hi)
  funext i
  exact sub_eq_zero.mp (van ((gen i).mp Submodule.mem_top))

/-- The original column j, after the row permutation σ. -/
def column (A : R → C → K) (σ : Equiv.Perm R) (j : C) (i : R) : K :=
  A (σ.symm i) j

/-- The span test is performed on the original, unpermuted matrix. -/
def Captures (A : R → C → K) (L : Submodule K (R → K)) (σ : Equiv.Perm R)
    (B : Finset C) : Prop :=
  ∀ j, column A σ j ∈ L ↔ column A 1 j ∈ span K (column A 1 '' (B : Set C))

theorem exists_columns (A : R → C → K) (L : Submodule K (R → K))
    [FiniteDimensional K L] (σ : Equiv.Perm R) :
    ∃ B : Finset C, B.card ≤ finrank K L ∧ Captures A L σ B := by
  obtain ⟨B,size,gen⟩ := small_indices (column A σ) L
  refine ⟨B,size,fun j => (gen j).trans ?_⟩
  let e := LinearEquiv.piCongrLeft' K (fun _ : R => K) σ
  have eq : span K (column A σ '' (B : Set C)) =
      (span K (column A 1 '' (B : Set C))).map e.toLinearMap := by
    rw [map_span,Set.image_image]
    rfl
  rw [eq]
  constructor
  · rintro ⟨x,hx,h⟩
    exact e.injective (show e x = e (column A 1 j) from h) ▸ hx
  · exact fun h => ⟨_,h,rfl⟩

open Classical in
/-- Retain the original indices, including those of omitted columns. -/
def record (A : R → C → K) (L : Submodule K (R → K)) (σ : Equiv.Perm R)
    (j : C) : Option (R → K) :=
  if column A σ j ∈ L then some (column A σ j) else none

/-- The column set determines membership, and the sampled inverse permutation
determines the values of all retained columns simultaneously. -/
theorem record_eq {A : R → C → K} {L : Submodule K (R → K)}
    {σ τ : Equiv.Perm R} {I : Finset R} {B : Finset C}
    (sep : Separates L I) (same : Set.EqOn σ.symm τ.symm I)
    (hs : Captures A L σ B) (ht : Captures A L τ B) :
    record A L σ = record A L τ := by
  funext j
  have iff := (hs j).trans (ht j).symm
  unfold record
  by_cases h : column A σ j ∈ L
  · rw [ite_eq_left h,ite_eq_left (iff.mp h)]
    exact congrArg some (sep _ h _ (iff.mp h) fun i hi => congrArg (fun r => A r j) (same hi))
  · rw [ite_eq_right h,ite_eq_right (mt iff.mpr h)]

/-- Count records by an injection of the separating rows into the original
row set and a subset of the original columns. No ordering of the latter is needed. -/
theorem record_count [Fintype R] [Fintype C] (A : R → C → K)
    (L : Submodule K (R → K)) :
    (Set.range (record A L)).ncard ≤
      (Fintype.card R).descFactorial (finrank K L) *
        ∑ k ∈ range (finrank K L + 1), (Fintype.card C).choose k := by
  classical
  obtain ⟨I,size,sep⟩ := exists_rows L
  let T := (range (finrank K L + 1)).biUnion fun k => powersetCard k (univ : Finset C)
  have bound : T.card ≤ ∑ k ∈ range (finrank K L + 1), (Fintype.card C).choose k := by
    unfold T
    apply card_biUnion_le.trans
    simp only [card_powersetCard,card_univ,le_refl]
  choose σ rep using fun x : Set.range (record A L) => x.property
  choose B small cap using fun x => exists_columns A L (σ x)
  have mem (x) : B x ∈ T :=
    mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (small x)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  let code : Set.range (record A L) → (I ↪ R) × T := fun x =>
    (⟨fun i => (σ x).symm i.val,fun _ _ h => Subtype.ext ((σ x).symm.injective h)⟩,
     ⟨B x,mem x⟩)
  have inj : Function.Injective code := by
    intro x y h
    obtain ⟨he,hb⟩ := Prod.mk.inj h
    have eq : B x = B y := congrArg Subtype.val hb
    apply Subtype.ext
    rw [← rep x,← rep y]
    apply record_eq sep _ (cap x) (eq.symm ▸ cap y)
    exact fun i hi => congrArg (fun f : I ↪ R => f ⟨i,hi⟩) he
  rw [← Nat.card_coe_set_eq]
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_embedding_eq,
    Fintype.card_coe,Fintype.card_coe,size]
  exact Nat.mul_le_mul_left _ bound

end HomSpanRecord
