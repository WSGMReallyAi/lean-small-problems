module
public import LeanSmallProblems.HomPolynomials.RigidWord

/-! # Gluing separate one-sided background certificates

A face is written in its own orientation. Its first index runs over the
old coordinates on its own side. It carries an explicit expression of
the new vector in the selected old ones. The use of a face assumes that
its old corrected rectangle agrees with each opposite correction on
the common retained indices, and that its extra vector has at most d
errors relative to the observed strip. We use a shortening bound only
on the retained old code. No joint completion of the new corner is assumed.
-/
@[expose] public section
noncomputable section
namespace HomGlue
open Finset Matrix Submodule HomRigid
variable {I J R C F : Type*} [Field F] {d K : ℕ}

structure Face (I J F : Type*) [Field F] where
  rect : Matrix I J F
  keep : Finset I
  coef : I → F
  extra : J → F
  expr : ∀ j, extra j = ∑ i ∈ keep, coef i * rect i j

def Face.core (X : Face I J F) : Matrix (↥X.keep) J F :=
  X.rect.submatrix Subtype.val id

def Agree (X : Face I J F) (Y : Face J I F) : Prop :=
  ∀ i ∈ X.keep, ∀ j ∈ Y.keep, X.rect i j = Y.rect j i

def Near (f g : I → F) (d : ℕ) : Prop :=
  ∃ S : Finset I, S.card ≤ d ∧ ∀ i, i ∉ S → f i = g i

def read (X : Face I J F) (Y : Face J I F) : F :=
  ∑ i ∈ X.keep, X.coef i * Y.extra i

variable {X X' : Face I J F} {Y Y' : Face J I F}

theorem Agree.swap (h : Agree X Y) : Agree Y X :=
  fun j hj i hi => (h i hi j hj).symm

/-- The same corner can be evaluated from either orientation. -/
theorem glue (h : Agree X Y) : read X Y = read Y X := by
  unfold read
  simp_rw [Y.expr,X.expr,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  rw [h i hi j hj,mul_left_comm]

/-- Every opposite face supplies a word of the same code on the
retained rows, even if the opposite retained sets are different. -/
theorem word (h : Agree X Y) :
    (fun i : ↥X.keep => Y.extra i.val) ∈ colSpace X.core := by
  have e : (fun i : ↥X.keep => Y.extra i.val) =
      ∑ j ∈ Y.keep, Y.coef j • X.core.col j := by
    funext i
    rw [Y.expr,Finset.sum_apply]
    refine sum_congr rfl fun j hj => ?_
    simp [Face.core,h i i.property j hj]
  rw [e]
  exact sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self j))

/-- Uniqueness with the row face held fixed. -/
theorem fixed (h : Agree X Y) (h' : Agree X Y')
    (sp : Spread (colSpace X.core) K) (small : 2 * d < K)
    {f : I → F} (a : Near Y.extra f d) (b : Near Y'.extra f d) :
    read X Y = read X Y' := by
  classical
  obtain ⟨S,hs,s⟩ := a
  obtain ⟨T,ht,t⟩ := b
  let U := univ.filter fun i : ↥X.keep => i.val ∈ S ∪ T
  have sz : U.card ≤ 2 * d := by
    rw [← card_image_of_injective U Subtype.val_injective]
    have sub : U.image Subtype.val ⊆ S ∪ T := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    exact (card_le_card sub).trans ((card_union_le S T).trans (by omega))
  have agree (i : ↥X.keep) (hi : i ∉ U) : Y.extra i.val = Y'.extra i.val := by
    simp only [U,mem_filter,mem_univ,true_and,mem_union,not_or] at hi
    exact (s _ hi.1).trans (t _ hi.2).symm
  have e := sp.word_unique (word h) (word h') agree sz small
  exact sum_congr rfl fun i hi => congrArg (X.coef i * ·) (congrFun e ⟨i,hi⟩)

/-- Both certificates may vary. The mixed agreement used below
is a consequence of the same cross-uniqueness test as the two originals. -/
theorem independent (xy : Agree X Y) (xy' : Agree X Y') (x'y' : Agree X' Y')
    (sx : Spread (colSpace X.core) K) (sy : Spread (colSpace Y'.core) K)
    (small : 2 * d < K) {f : I → F} {g : J → F}
    (a : Near X.extra g d) (a' : Near X'.extra g d)
    (b : Near Y.extra f d) (b' : Near Y'.extra f d) :
    read X Y = read X' Y' := by
  calc
    _ = read X Y' := fixed xy xy' sx small b b'
    _ = read Y' X := glue xy'
    _ = read Y' X' := fixed xy'.swap x'y'.swap sy small a a'
    _ = _ := (glue x'y').symm

/-- True-value substitution. If the second pair is available from the
true background, and its row combination holds in a linear space including
the hidden coordinate, the forecast equals evaluation at that coordinate. -/
theorem correct {W : Type*} [AddCommGroup W] [Module F W]
    (xy : Agree X Y) (xy' : Agree X Y') (x'y' : Agree X' Y')
    (sx : Spread (colSpace X.core) K) (sy : Spread (colSpace Y'.core) K)
    (small : 2 * d < K) {f : I → F} {g : J → F}
    (a : Near X.extra g d) (a' : Near X'.extra g d)
    (b : Near Y.extra f d) (b' : Near Y'.extra f d)
    (p : I → W) (x : W) (φ : W →ₗ[F] F)
    (strip : ∀ i, Y'.extra i = φ (p i))
    (combo : x = ∑ i ∈ X'.keep, X'.coef i • p i) :
    read X Y = φ x := by
  rw [independent xy xy' x'y' sx sy small a a' b b',combo,map_sum]
  unfold read
  simp only [strip,map_smul,smul_eq_mul]

def table (rows : R → Face I J F) (cols : C → Face J I F) : Matrix R C F :=
  Matrix.of fun u v => read (rows u) (cols v)

/-- One choice per row and column suffices to factor the whole forecast. -/
theorem rank_table [Fintype I] [Finite C]
    (rows : R → Face I J F) (cols : C → Face J I F) :
    (table rows cols).rank ≤ Fintype.card I := by
  classical
  let P : Matrix R I F := Matrix.of fun u i =>
    if i ∈ (rows u).keep then (rows u).coef i else 0
  let Q : Matrix I C F := Matrix.of fun i v => (cols v).extra i
  have eq : table rows cols = P * Q := by
    ext u v
    simp only [table,P,Q,Matrix.of_apply,read,Matrix.mul_apply,ite_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [eq]
  exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)

/-- If both orientations agree, either side bounds the rank. -/
theorem rank_min [Fintype I] [Fintype J] [Finite C] [Finite R]
    (rows : R → Face I J F) (cols : C → Face J I F)
    (h : ∀ u v, Agree (rows u) (cols v)) :
    (table rows cols).rank ≤ min (Fintype.card I) (Fintype.card J) := by
  refine le_min (rank_table rows cols) ?_
  have eq : (table rows cols)ᵀ = table cols rows := by
    ext v u
    exact glue (h u v)
  rw [← Matrix.rank_transpose,eq]
  exact rank_table cols rows

/-- A local certificate is tested solely against the old observations
and its own observed strip. No test involves the extra corner. -/
structure Valid (X : Face I J F) (M : Matrix I J F) (g : J → F) (d K : ℕ) : Prop where
  spread : Spread (colSpace X.core) K
  rows : ∀ i, Near (X.rect.row i) (M.row i) d
  cols : ∀ j, Near (X.rect.col j) (M.col j) d
  strip : Near X.extra g d

variable {M : Matrix I J F} {f : I → F} {g : J → F}

open Classical in
theorem Near.compare {x y z : I → F} (a : Near x z d) (b : Near y z d)
    (S : Finset I) :
    #{i : ↥S | x i.val - y i.val ≠ 0} ≤ 2 * d := by
  obtain ⟨U,hu,u⟩ := a
  obtain ⟨V,hv,v⟩ := b
  rw [← card_image_of_injective _ Subtype.val_injective]
  apply le_trans _ ((card_union_le U V).trans (by omega : U.card + V.card ≤ 2 * d))
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  by_contra h
  simp only [mem_union,not_or] at h
  exact (mem_filter.mp hj).2 (sub_eq_zero.mpr ((u _ h.1).trans (v _ h.2).symm))

/-- Compatibility on the protected rectangle is automatic by cross uniqueness. -/
theorem Valid.agree (hx : Valid X M g d K) (hy : Valid Y Mᵀ f d K)
    (small : 4 * d < K) : Agree X Y := by
  classical
  let A := X.core.submatrix id (Subtype.val : ↥Y.keep → J)
  let B := (Y.core.submatrix id (Subtype.val : ↥X.keep → I))ᵀ
  have eq : A = B := by
    apply cross_unique (d := 2*d) (hx.spread.select_columns Subtype.val)
      (hy.spread.select_columns Subtype.val) _ _ (by omega)
    · exact fun j => (hx.cols j.val).compare (hy.rows j.val) X.keep
    · exact fun i => (hx.rows i.val).compare (hy.cols i.val) Y.keep
  intro i hi j hj
  exact congrArg (fun P => P ⟨i,hi⟩ ⟨j,hj⟩) eq

/-- Fully local form of independence, with no pairwise assumptions. -/
theorem unique_read (hx : Valid X M g d K) (hy : Valid Y Mᵀ f d K)
    (hx' : Valid X' M g d K) (hy' : Valid Y' Mᵀ f d K) (small : 4 * d < K) :
    read X Y = read X' Y' :=
  independent (hx.agree hy small) (hx.agree hy' small) (hx'.agree hy' small)
    hx.spread hy'.spread (by omega) hx.strip hx'.strip hy.strip hy'.strip

/-- Local certificates give the true corner provided true faces are
admissible and the true row dependence extends to the hidden coordinate. -/
theorem true_read {W : Type*} [AddCommGroup W] [Module F W]
    (hx : Valid X M g d K) (hy : Valid Y Mᵀ f d K)
    (hx' : Valid X' M g d K) (hy' : Valid Y' Mᵀ f d K) (small : 4 * d < K)
    (p : I → W) (x : W) (φ : W →ₗ[F] F)
    (strip : ∀ i, Y'.extra i = φ (p i))
    (combo : x = ∑ i ∈ X'.keep, X'.coef i • p i) :
    read X Y = φ x :=
  correct (hx.agree hy small) (hx.agree hy' small) (hx'.agree hy' small)
    hx.spread hy'.spread (by omega) hx.strip hx'.strip hy.strip hy'.strip p x φ strip combo

end HomGlue
