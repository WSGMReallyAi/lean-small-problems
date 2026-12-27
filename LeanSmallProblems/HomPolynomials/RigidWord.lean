module
public import LeanSmallProblems.HomPolynomials.RigidCross

/-! # Separation and puncturing of spaces with bounded shortening dimensions

Deleting D coordinates costs at most D units of spread. The retained coordinates
may be repeated and the generating columns may be selected arbitrarily.
-/

@[expose] public section
namespace HomRigid
open Module Matrix Submodule Finset

variable {I J M N F : Type*} [Field F] {K d : ℕ}

/-- Reading a vector on the selected coordinates. -/
def readCoords (F : Type*) [Field F] (p : J → I) : (I → F) →ₗ[F] (J → F) where
  toFun x := x ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Finite I] {U V : Submodule F (I → F)}

/-- A nonzero codeword needs at least K coordinates. -/
theorem Spread.distance (h : Spread U K) {x : I → F} (hx : x ∈ U) (nz : x ≠ 0)
    {S : Finset I} (support : ∀ i, i ∉ S → x i = 0) : K ≤ S.card := by
  let W := U ⊓ supported F S
  have pos : 0 < finrank F W := finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨x,hx,support⟩,fun e => nz (congrArg Subtype.val e)⟩
  exact le_trans (Nat.le_mul_of_pos_right K pos) (h S)

/-- Two words in U agreeing outside a small set are equal. -/
theorem Spread.word_unique (h : Spread U K) {x y : I → F} (hx : x ∈ U) (hy : y ∈ U)
    {S : Finset I} (same : ∀ i, i ∉ S → x i = y i)
    (size : S.card ≤ d) (small : d < K) : x = y := by
  by_contra ne
  exact (Nat.not_le.mpr (lt_of_le_of_lt size small))
    (h.distance (U.sub_mem hx hy) (sub_ne_zero.mpr ne) (S := S)
      (fun i hi => sub_eq_zero.mpr (same i hi)))

/-- Passing to a subspace cannot worsen a shortening bound. -/
theorem Spread.subspace (h : Spread U K) (inc : V ≤ U) : Spread V K := by
  intro S
  exact (Nat.mul_le_mul_left K (Submodule.finrank_mono
    (inf_le_inf_right (supported F S) inc))).trans (h S)

/-- Puncture any set of at most d coordinates. The retained positions
need not be in their original order and may be repeated. -/
theorem Spread.puncture (h : Spread U (K + d)) (p : J → I) (D : Finset I)
    (size : D.card ≤ d) (cover : ∀ i, i ∉ D → ∃ j, p j = i) :
    Spread (U.map (readCoords F p)) K := by
  classical
  intro S
  let W := U ⊓ supported F (S.image p ∪ D)
  let Z := U.map (readCoords F p) ⊓ supported F S
  have inc : Z ≤ W.map (readCoords F p) := by
    rintro _ ⟨⟨x,hx,rfl⟩,supp⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    intro i hi
    obtain ⟨j,rfl⟩ := cover i (fun mem => hi (mem_union_right _ mem))
    exact supp j (fun mem => hi (mem_union_left _ (mem_image_of_mem p mem)))
  have dim : finrank F Z ≤ finrank F W :=
    (Submodule.finrank_mono inc).trans (Submodule.finrank_map_le _ _)
  have b : (K + d) * finrank F Z ≤ S.card + d :=
    (Nat.mul_le_mul_left _ dim).trans ((h _).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le size)))
  change K * finrank F Z ≤ S.card
  rw [Nat.add_mul] at b
  by_cases zero : finrank F Z = 0
  · rw [zero,Nat.mul_zero]
    exact Nat.zero_le _
  · exact Nat.le_of_add_le_add_right
      ((Nat.add_le_add_left (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero zero)) _).trans b)

/-- The one-coordinate case of puncturing. -/
theorem Spread.delete_one {W : Submodule F (Option I → F)} (h : Spread W (K + 1)) :
    Spread (W.map (readCoords F some)) K := by
  apply h.puncture some {none} (by simp)
  intro i hi
  cases i with
  | none => exact False.elim (hi (mem_singleton_self _))
  | some j => exact ⟨j,rfl⟩

/-- Arbitrary selection, omission or repetition of generating columns
keeps the full shortening bound. -/
theorem Spread.select_columns {A : Matrix I M F} (h : Spread (colSpace A) K)
    (q : N → M) : Spread (colSpace (A.submatrix id q)) K := by
  apply h.subspace
  apply span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨q j,rfl⟩

/-- Selecting both rows and columns charges only the omitted rows. -/
theorem Spread.submatrix [Finite J] {A : Matrix I M F} (h : Spread (colSpace A) (K + d))
    (p : J → I) (q : N → M) (D : Finset I)
    (size : D.card ≤ d) (cover : ∀ i, i ∉ D → ∃ j, p j = i) :
    Spread (colSpace (A.submatrix p q)) K := by
  apply (h.puncture p D size cover).subspace
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨A.col (q j),subset_span (Set.mem_range_self _),rfl⟩

omit [Finite I] in
open Classical in
/-- Direct support-size formulation using the set of unequal coordinates. -/
theorem Spread.sparse_unique [Fintype I] (h : Spread U K) {x y : I → F}
    (hx : x ∈ U) (hy : y ∈ U) (size : #{i | x i ≠ y i} ≤ d)
    (small : d < K) : x = y := by
  apply h.word_unique hx hy _ size small
  intro i hi
  by_contra ne
  exact hi (mem_filter.mpr ⟨mem_univ _,ne⟩)

end HomRigid
