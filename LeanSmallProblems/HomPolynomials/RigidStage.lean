module
public import LeanSmallProblems.HomPolynomials.RigidBudget
public import LeanSmallProblems.HomPolynomials.RigidWord

/-! # From the rank cost to a certificate on a visible rectangle

The choice of coordinates retained in the minimum is allowed to depend on
the explanation. An unchanged cost gives a single good row set containing
the whole new batch, even after restricting to a smaller set of columns.
-/
@[expose] public section
noncomputable section
namespace HomRigid
open Module Matrix Submodule Finset

variable {I J M F : Type*} [Field F]

def rowRank (A : Matrix I J F) (S : Finset I) :=
  (A.submatrix (fun i : S => i.val) id).rank

theorem rowRank_mono [Finite J] (A : Matrix I J F) : Monotone (rowRank A) := by
  intro S T h
  let inc : S → T := fun i => ⟨i.val,h i.property⟩
  exact (A.submatrix (fun i : T => i.val) id).rank_submatrix_le inc id

theorem rowRank_bound [Finite J] (A : Matrix I J F) (S : Finset I) :
    rowRank A S ≤ A.rank :=
  A.rank_submatrix_le _ _

/-- Restricting to a subset of the rows loses at least the dimension of
any column subspace supported away from that subset. -/
theorem loss [Finite I] [Finite J] (A : Matrix I J F) (p : M → I)
    (S : Finset I) (miss : ∀ m, p m ∉ S) :
    (A.submatrix p id).rank +
    finrank F (colSpace A ⊓ supported F S : Submodule F (I → F)) ≤ A.rank := by
  let U := colSpace A
  let f := readCoords F p
  let T := f.comp U.subtype
  have img : T.range = colSpace (A.submatrix p id) := by
    rw [LinearMap.range_comp,range_subtype]
    unfold U colSpace
    rw [map_span,← Set.range_comp]
    rfl
  have inc : U ⊓ supported F S ≤ T.ker.map U.subtype := by
    rintro x ⟨hx,hs⟩
    refine ⟨⟨x,hx⟩, LinearMap.mem_ker.mpr ?_,rfl⟩
    funext m
    exact hs _ (miss m)
  have ker := (Submodule.finrank_mono inc).trans (finrank_map_le _ _)
  have eq := T.finrank_range_add_finrank_ker
  rw [img] at eq
  unfold U colSpace at eq
  rw [finrank_span_range_col,finrank_span_range_col] at eq
  rw [← eq]
  exact Nat.add_le_add_left ker _

variable [DecidableEq I] [Finite J] {K : ℕ}

/-- A flat extension gives spread on all retained rows including the added ones. -/
theorem optimal_spread (A : Matrix I J F) {S R T : Finset I}
    (opt : HomBudget.Optimal (rowRank A) K S R)
    (flat : rowRank A (R ∪ T) = rowRank A R) :
    Spread (colSpace (A.submatrix (fun i : ↥(R ∪ T) => i.val) id)) K := by
  classical
  intro Z
  let L := R \ Z.image Subtype.val
  have l : L ⊆ R := sdiff_subset
  let p : L → ↥(R ∪ T) := fun i => ⟨i.val,mem_union_left _ (l i.property)⟩
  have miss (m : L) : p m ∉ Z := fun h =>
    (mem_sdiff.mp m.property).2 (mem_image_of_mem Subtype.val h)
  have a := loss (A.submatrix (fun i : ↥(R ∪ T) => i.val) id) p Z miss
  have b := HomBudget.deletion (rowRank A) K opt l
  have size : (R \ L).card ≤ Z.card := by
    apply le_trans _ (card_image_le (f := Subtype.val) (s := Z))
    apply card_le_card
    intro i hi
    exact by_contra fun h => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  apply le_trans _ (b.trans size)
  apply Nat.mul_le_mul_left
  rw [← flat]
  exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact a)


/-- The good coordinates can be reused after observing any list of columns. -/
theorem flat_certificate (A : Matrix I J F) {S T : Finset I} (pos : 0 < K)
    (dis : Disjoint S T)
    (flat : HomBudget.mu (rowRank A) K (S ∪ T) = HomBudget.mu (rowRank A) K S)
    (cols : M → J) :
    ∃ R ⊆ S, rowRank A (R ∪ T) = rowRank A R ∧
      Spread (colSpace (A.submatrix (fun i : ↥(R ∪ T) => i.val) cols)) K := by
  obtain ⟨R,opt,eq⟩ := HomBudget.flat _ K (rowRank_mono A) pos dis flat
  exact ⟨R,opt.1,eq,(optimal_spread A opt eq).select_columns cols⟩

section Layers
omit [DecidableEq I] [Finite J]
theorem add_rank [Finite I] (A B : Matrix I J F) : (A + B).rank ≤ A.rank + B.rank := by
  have h := rank_difference A (-B)
  have e : colSpace (-B) ≤ colSpace B := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (colSpace B).neg_mem (subset_span (Set.mem_range_self j))
  have f := finrank_mono e
  unfold colSpace at f
  rw [finrank_span_range_col,finrank_span_range_col] at f
  rw [sub_neg_eq_add] at h
  exact h.trans (Nat.add_le_add_left f _)

/-- An arbitrary finite sum has no cost per layer in the rank estimate. -/
theorem layers [Finite I] {ι : Type*} (S : Finset ι) (B : ι → Matrix I J F) :
    (∑ i ∈ S, B i).rank ≤ ∑ i ∈ S, (B i).rank := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ni ih =>
    rw [sum_insert ni,sum_insert ni]
    exact (add_rank _ _).trans (Nat.add_le_add_left ih _)
end Layers
end HomRigid

namespace HomLock

/-- A state need only retain the visible record. Its potential can be a
lower bound shared by all compatible hidden explanations. -/
theorem finish {Ω : Type*} (cost potential : Ω → ℕ) (done : Ω → Prop)
    (start : Ω) (B b : ℕ) (cap : ∀ x, potential x ≤ B)
    (step : ∀ x, ¬done x → ∃ y, potential x < potential y ∧ cost y ≤ cost x + b) :
    ∃ x, done x ∧ cost x ≤ cost start + b * (B - potential start) := by
  suffices ∀ n : ℕ, ∀ x, B - potential x ≤ n → ∃ y, done y ∧ cost y ≤ cost x + b * n from
    this _ start le_rfl
  intro n
  induction n with
  | zero =>
    intro x low
    refine ⟨x,?_,by simp⟩
    by_contra fail
    obtain ⟨y,inc,_⟩ := step x fail
    have := cap y
    omega
  | succ n ih =>
    intro x low
    by_cases good : done x
    · exact ⟨x,good,Nat.le_add_right _ _⟩
    obtain ⟨y,inc,c⟩ := step x good
    obtain ⟨z,hz,e⟩ := ih y (by omega)
    refine ⟨z,hz,?_⟩
    rw [Nat.mul_succ]
    omega

end HomLock
