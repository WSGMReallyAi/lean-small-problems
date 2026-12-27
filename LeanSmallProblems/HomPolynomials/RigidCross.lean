module
public import LeanSmallProblems.HomPolynomials.RigidPeel
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # A cross criterion for uniqueness of sparse changes

The image of X = A − B on the kernel of B lies in both column spaces of
A and X. Its rank deficit in X is exactly the dimension of the intersection
of the row spaces of B and X. This permits a shortening hypothesis on
only the column space of A and only the row space of B.
-/

@[expose] public section
noncomputable section
namespace HomRigid
open Matrix Submodule Module

variable {I J F : Type*} [Field F]

def colSpace (A : Matrix I J F) := span F (Set.range A.col)
def rowSpace (A : Matrix I J F) := span F (Set.range A.row)

theorem rowSpace_stack (X B : Matrix I J F) :
    rowSpace (fromRows X B) = rowSpace B ⊔ rowSpace X := by
  unfold rowSpace
  rw [← span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inr ⟨i,rfl⟩
    | inr i => exact Or.inl ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Sum.inr i,rfl⟩
    · exact ⟨Sum.inl i,rfl⟩

section Restriction
variable [Fintype J]

theorem ker_stack (X B : Matrix I J F) :
    (fromRows X B).mulVecLin.ker = B.mulVecLin.ker ⊓ X.mulVecLin.ker := by
  ext y
  rw [mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker]
  change fromRows X B *ᵥ y = 0 ↔ B *ᵥ y = 0 ∧ X *ᵥ y = 0
  rw [fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inr i), funext fun i => congrFun h (Sum.inl i)⟩
  · rintro ⟨hb,hx⟩
    rw [hb,hx]
    funext i
    cases i <;> rfl

/-- The rank lost on restriction to the kernel of B measures common row vectors. -/
theorem row_loss [Finite I] (X B : Matrix I J F) :
    finrank F (X.mulVecLin.comp B.mulVecLin.ker.subtype).range +
    finrank F (rowSpace B ⊓ rowSpace X : Submodule F (J → F)) = X.rank := by
  let T := X.mulVecLin.comp B.mulVecLin.ker.subtype
  have hk : finrank F T.ker = finrank F (fromRows X B).mulVecLin.ker := by
    have em := (equivMapOfInjective B.mulVecLin.ker.subtype
      (fun _ _ h => Subtype.ext h) T.ker).finrank_eq
    rw [ker_stack]
    unfold T at em ⊢
    rwa [LinearMap.ker_comp, map_comap_subtype] at em
  have res := T.finrank_range_add_finrank_ker
  rw [hk] at res
  have hb := B.mulVecLin.finrank_range_add_finrank_ker
  have hs := (fromRows X B).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at hb hs
  have dim := finrank_sup_add_finrank_inf_eq (rowSpace B) (rowSpace X)
  rw [← rowSpace_stack] at dim
  unfold rowSpace at dim
  rw [finrank_span_range_row, finrank_span_range_row, finrank_span_range_row] at dim
  unfold rowSpace
  unfold T at res
  omega

/-- On ker B the actions of X and A agree. -/
theorem range_on_ker {A B X : Matrix I J F} (diff : X = A - B) :
    (X.mulVecLin.comp B.mulVecLin.ker.subtype).range ≤ colSpace A ⊓ colSpace X := by
  unfold colSpace
  rw [← range_mulVecLin, ← range_mulVecLin]
  rintro _ ⟨y,rfl⟩
  refine ⟨⟨y,?_⟩,⟨y,rfl⟩⟩
  have hy : B *ᵥ y.val = 0 := y.property
  change A *ᵥ y.val = X *ᵥ y.val
  rw [diff, sub_mulVec, hy, sub_zero]

end Restriction

/-- The rank of X is bounded by two cross-intersection dimensions. -/
theorem cross_rank [Finite I] [Finite J] {A B X : Matrix I J F} (diff : X = A - B) :
    X.rank ≤ finrank F (colSpace A ⊓ colSpace X : Submodule F (I → F)) +
      finrank F (rowSpace B ⊓ rowSpace X : Submodule F (J → F)) := by
  let := Fintype.ofFinite J
  rw [← row_loss X B]
  exact Nat.add_le_add_right (Submodule.finrank_mono (range_on_ker diff)) _

/-- Vectors that vanish outside S. -/
def supported (F : Type*) [Field F] (S : Finset I) : Submodule F (I → F) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply, hx i hi, smul_zero]

/-- A bound on the dimension of every shortening of the space. -/
def Spread (U : Submodule F (I → F)) (K : ℕ) : Prop :=
  ∀ S : Finset I, K * finrank F (U ⊓ supported F S : Submodule F (I → F)) ≤ S.card

theorem colSpace_supported [Fintype I] (X : Matrix I J F) :
    colSpace X ≤ supported F (activeRows X) := by
  classical
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩ i hi
  by_contra nz
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,nz⟩)

/-- Sparsity and the shortening bound together control an intersection. -/
theorem Spread.col_bound [Fintype I] {U : Submodule F (I → F)} {K d : ℕ}
    (spread : Spread U K) (X : Matrix I J F) (h : ColSparse X d) :
    K * finrank F (U ⊓ colSpace X : Submodule F (I → F)) ≤ d * X.rank := by
  exact (Nat.mul_le_mul_left K (Submodule.finrank_mono
    (inf_le_inf_left U (colSpace_supported X)))).trans
      ((spread _).trans (nonzero_rows X h))

theorem Spread.row_bound [Fintype J] [Finite I] {V : Submodule F (J → F)} {K e : ℕ}
    (spread : Spread V K) (X : Matrix I J F) (h : ColSparse Xᵀ e) :
    K * finrank F (V ⊓ rowSpace X : Submodule F (J → F)) ≤ e * X.rank := by
  have bound := spread.col_bound Xᵀ h
  rw [rank_transpose] at bound
  exact bound

/-- Numerical form. Nonzero rank requires d/K + e/L ≥ 1 when K,L > 0. -/
theorem cross_budget {K L d e a b x : ℕ} (cross : x ≤ a + b)
    (col : K * a ≤ d * x) (row : L * b ≤ e * x) (small : L * d + K * e < K * L) :
    x = 0 := by
  have h : (K * L) * x ≤ (L * d + K * e) * x := calc
    _ ≤ (K * L) * (a + b) := Nat.mul_le_mul_left _ cross
    _ = L * (K * a) + K * (L * b) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm K L a]
    _ ≤ L * (d * x) + K * (e * x) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ col) (Nat.mul_le_mul_left _ row)
    _ = _ := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  by_contra nz
  exact (Nat.not_lt.mpr h) (Nat.mul_lt_mul_of_pos_right small (Nat.pos_of_ne_zero nz))

theorem active_of_nonzero [Fintype I] {X : Matrix I J F} {i : I} {j : J} (nz : X i j ≠ 0) :
    i ∈ activeRows X := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,nz⟩

section Uniqueness
variable [Fintype I] [Fintype J] {K L d e : ℕ}

/-- Jointly sparse changes vanish under asymmetric shortening bounds. -/
theorem cross_zero {A B X : Matrix I J F} (diff : X = A - B)
    (u : Spread (colSpace A) K) (v : Spread (rowSpace B) L)
    (col : ColSparse X d) (row : ColSparse Xᵀ e)
    (small : L * d + K * e < K * L) : X = 0 := by
  have zero := cross_budget (cross_rank diff) (u.col_bound X col) (v.row_bound X row) small
  have none : activeRows X = ∅ := by
    apply Finset.card_eq_zero.mp
    exact Nat.eq_zero_of_le_zero (by simpa only [zero, Nat.mul_zero] using nonzero_rows X col)
  classical
  ext i j
  by_contra nz
  have hi := active_of_nonzero (X := X) (i := i) (j := j) nz
  rw [none] at hi
  exact Finset.notMem_empty i hi

/-- In the symmetric case a strict shortening factor above twice the
maximum number of nonzeros per row or column gives uniqueness. -/
theorem cross_unique {A B : Matrix I J F}
    (u : Spread (colSpace A) K) (v : Spread (rowSpace B) K)
    (col : ColSparse (A - B) d) (row : ColSparse (A - B)ᵀ d)
    (small : 2 * d < K) : A = B := by
  apply sub_eq_zero.mp
  apply cross_zero rfl u v col row
  rw [← Nat.mul_add, ← two_mul]
  exact Nat.mul_lt_mul_of_pos_left small (Nat.lt_of_le_of_lt (Nat.zero_le _) small)

end Uniqueness

/-- A space generated by constant vectors has full spread. -/
theorem constant_spread [Fintype I] {X : Matrix I J F} (f : J → F)
    (h : ∀ i j, X i j = f j) : Spread (colSpace X) (Fintype.card I) := by
  classical
  let u : I → F := fun _ => 1
  have inc : colSpace X ≤ span F {u} := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply mem_span_singleton.mpr
    refine ⟨f j,?_⟩
    funext i
    change f j * 1 = X i j
    rw [mul_one,h]
  intro S
  by_cases full : S = Finset.univ
  · have dim : finrank F (span F {u}) ≤ 1 := by
      simpa using finrank_span_le_card (R := F) ({u} : Set (I → F))
    have small := (Submodule.finrank_mono (inf_le_left.trans inc :
      colSpace X ⊓ supported F S ≤ span F {u})).trans dim
    simpa only [full, Finset.card_univ, Nat.mul_one] using
      Nat.mul_le_mul_left (Fintype.card I) small
  · obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
      by_contra! all
      exact full (Finset.eq_univ_of_forall all)
    have empty : colSpace X ⊓ supported F S = ⊥ := by
      apply eq_bot_iff.mpr
      rintro v ⟨hv,z⟩
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp (inc hv)
      have vanish : a * 1 = 0 := z i hi
      rw [mul_one] at vanish
      rw [vanish,zero_smul]
      exact zero_mem _
    rw [empty,finrank_bot,Nat.mul_zero]
    exact Nat.zero_le _

private theorem twoBlock_sparse {d : ℕ} {X : Matrix (Bool × Fin d) (Bool × J) F}
    (h : ∀ i j, i.1 = j.1 → X i j = 0) : ColSparse X d := by
  classical
  intro j
  let S := ({!j.1} : Finset Bool) ×ˢ (Finset.univ : Finset (Fin d))
  have size : S.card = d := by simp [S]
  apply le_trans _ size.le
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ?_,Finset.mem_univ _⟩
  exact Bool.eq_not_iff.mpr (fun eq => (Finset.mem_filter.mp hi).2 (h i j eq))

/-- The strict threshold is sharp over every field. With K = 2d and L = 2e,
the cross condition is exactly at equality, yet both matrices can differ. -/
theorem cross_boundary (F : Type*) [Field F] {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∃ A B : Matrix (Bool × Fin d) (Bool × Fin e) F,
      Spread (colSpace A) (2*d) ∧ Spread (rowSpace B) (2*e) ∧
      ColSparse (A - B) d ∧ ColSparse (A - B)ᵀ e ∧ A ≠ B := by
  let f : Bool → F := fun t => if t then 1 else 0
  let A : Matrix (Bool × Fin d) (Bool × Fin e) F := Matrix.of fun _ j => f j.1
  let B : Matrix (Bool × Fin d) (Bool × Fin e) F := Matrix.of fun i _ => f i.1
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · simpa using constant_spread (X := A) (fun j => f j.1) (fun _ _ => rfl)
  · change Spread (colSpace Bᵀ) _
    simpa using constant_spread (X := Bᵀ) (fun i => f i.1) (fun _ _ => rfl)
  · apply twoBlock_sparse
    exact fun _ _ eq => sub_eq_zero.mpr (congrArg f eq.symm)
  · apply twoBlock_sparse
    exact fun _ _ eq => sub_eq_zero.mpr (congrArg f eq)
  · intro eq
    have bad := congrArg (fun X : Matrix (Bool × Fin d) (Bool × Fin e) F =>
      X (false,⟨0,hd⟩) (true,⟨0,he⟩)) eq
    exact one_ne_zero (show (1 : F) = 0 from bad)

end HomRigid
