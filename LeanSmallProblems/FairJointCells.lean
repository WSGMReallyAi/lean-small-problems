module

public import LeanSmallProblems.FairJointDouble

/-! Two incompatible requests in a core of q+2 goods. The additional
agents each receive a single good outside the core. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G : Type*} [Finite I] [Finite G] {A B C D : Set G} {k a b q : ℕ}

def high (A B : Set G) (k : ℕ) (W : Set G) := B ⊆ W ∨ (A \ W).ncard ≤ k

omit [Finite I] [Finite G] in
lemma conflict (s : (B ∩ D).Nonempty) (l : b < (B ∩ C).ncard)
    (r : a < (A ∩ D).ncard) (h : a + b < (A ∩ C).ncard)
    [Finite G] {W Z : Set G} (w : high A B a W) (z : high C D b Z)
    (p : Disjoint W Z) : False := by
  have no := disjoint_left.mp p
  rcases w with x|x <;> rcases z with y|y
  · obtain ⟨_,i,j⟩ := s
    exact no (x i) (y j)
  · exact l.not_ge ((ncard_le_ncard (show B ∩ C ⊆ C \ Z by grind)).trans y)
  · exact r.not_ge ((ncard_le_ncard (show A ∩ D ⊆ A \ W by grind)).trans x)
  exact h.not_ge ((ncard_le_ncard (show A ∩ C ⊆ (A \ W) ∪ (C \ Z) by grind)).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add x y)))

open scoped Classical in
noncomputable def value (A B : Set G) (k : ℕ) (W : Set G) :=
  W.ncard + if (A \ W).ncard ≤ k then 2 * Nat.card G + 2 else
    if B ⊆ W then Nat.card G + 1 else 0

lemma increasing (A B : Set G) (k : ℕ) : StrictMono (value A B k) := by
  intro W Z h
  have := ncard_lt_ncard h
  have le := ncard_le_ncard (sdiff_subset_sdiff_right (s := A) h.1)
  have z : B ⊆ W → B ⊆ Z := fun s ↦ s.trans h.1
  unfold value
  split_ifs <;> first | omega | tauto

lemma above {W : Set G} (v : value A B k B ≤ value A B k W) : high A B k W := by
  by_contra h
  unfold high at h
  have := ncard_le_card W
  unfold value at v
  split_ifs at v <;> first | omega | tauto

lemma prepared (size : Nat.card G = Nat.card I + q) {i j : I} (ne : i ≠ j)
    (a : k < A.ncard) (b : B.Nonempty) (s : Disjoint A B)
    (z : A.ncard + B.ncard = q + 2) :
    ∃ X, Feasible X ∧ live X = univ ∧ X i = B ∧ X j = A := by
  classical
  let Z (l : I) := if l = i then B else if l = j then A else ∅
  have zi : Z i = B := by simp [Z]
  have zj : Z j = A := by simp [Z,ne.symm]
  have f : Feasible Z := by
    have := disjoint_left.mp s
    intro l w h r t
    unfold Z at r t
    split_ifs at r t <;> grind
  have l : live Z = {i,j} := by
    ext w
    have non := (ncard_pos (toFinite _)).mp (Nat.zero_le k |>.trans_lt a)
    by_cases hi : w = i
    · simp [live,hi,zi,b]
    by_cases hj : w = j <;> simp [live,Z,hi,hj,ne.symm,non]
  have un : (⋃ w, Z w) = A ∪ B := by
    apply Subset.antisymm
    · refine iUnion_subset fun w ↦ ?_
      unfold Z
      split_ifs <;> simp
    exact union_subset (zj ▸ subset_iUnion Z j) (zi ▸ subset_iUnion Z i)
  have lo := ncard_le_card ({i,j} : Set I)
  rw [ncard_pair ne] at lo
  obtain ⟨X,x,y,h⟩ := fill_face f (subset_univ _) (by
    rw [used,un,ncard_union_eq s,l,ncard_sdiff (subset_univ _),ncard_pair ne,ncard_univ]
    omega)
  have p : B ⊆ X i := zi ▸ h i
  have r : A ⊆ X j := zj ▸ h j
  have := pair_size x y size ne
  have := ncard_le_ncard p
  have := ncard_le_ncard r
  exact ⟨X,x,y,(eq_of_subset_of_ncard_le p (by omega)).symm,
    (eq_of_subset_of_ncard_le r (by omega)).symm⟩

omit [Finite I] in
lemma fails {u : I → Set G → ℕ} {i j : I} (v : u i = value A B k)
    (s : Disjoint A B) (a : k < A.ncard) {X : I → Set G} (x : X i = B) (y : X j = A) :
    ¬ Pass u X j {i} k := by
  rintro ⟨H,_,l,t⟩
  have w := t i rfl
  rw [x,y,v] at w
  have z : (A \ (A \ H)).ncard ≤ k :=
    (ncard_le_ncard (show A \ (A \ H) ⊆ H by grind)).trans l
  have := ncard_le_card B
  have eq : A \ B = A := by have := disjoint_left.mp s; ext; grind
  simp only [value,eq,ite_eq_left z,ite_eq_right a.not_ge,Subset.rfl,ite_true] at w
  omega

end FairMany.Atlas.Joint
