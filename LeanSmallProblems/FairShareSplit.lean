module

public import LeanSmallProblems.FairShareShape

/-! Splitting the private supply after choosing an arbitrary set of
outgoing goods. All bounds are uniform in the number of other pairs. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} {k : ℕ} (P : PairBlock G k) {R E : Set G}

def center := P.M \ (P.W true ∪ P.W false)

variable [Finite G]

lemma center_size : P.center.ncard = 2*k+1 := by
  have d : Disjoint (P.W true) (P.W false) := P.apart true
  have := ncard_sdiff_add_ncard_of_subset (union_subset (P.sub true) (P.sub false))
  rw [ncard_union_eq d,P.small,P.small,P.size] at this
  unfold center
  omega

lemma give (hk : 0 < k) (sub : R ⊆ P.center) (two : 2 ≤ R.ncard) :
    ∃ A B, Disjoint A B ∧ A ∪ B = (P.M \ R) ∪ {P.z} ∧ P.z ∈ A ∧
      P.Source A B ∧ P.Peace A B := by
  have sm : R ⊆ P.M := sub.trans sdiff_subset
  have h : P.W true ⊆ P.M \ R :=
    fun _ w ↦ ⟨P.sub _ w,fun r ↦ (sub r).2 (.inl w)⟩
  have v : P.W false ⊆ P.M \ R :=
    fun _ w ↦ ⟨P.sub _ w,fun r ↦ (sub r).2 (.inr w)⟩
  have left : P.W true ⊆ (P.M \ R) \ P.W false :=
    fun _ w ↦ ⟨h w,disjoint_left.mp (P.apart true) w⟩
  have s := ncard_sdiff_add_ncard_of_subset sm
  have t := ncard_sdiff_add_ncard_of_subset v
  rw [P.size] at s
  rw [P.small] at t
  let l := max (k+1) ((P.M \ R).ncard - (2*k+1))
  have lower := ncard_le_ncard left
  rw [P.small] at lower
  obtain ⟨U,w,inside,c⟩ := exists_subsuperset_card_eq (n := l) left
    (by rw [P.small]; exact le_max_left _ _) (by unfold l; omega)
  have u : U ⊆ P.M \ R := inside.trans sdiff_subset
  let V := (P.M \ R) \ U
  have m : P.W false ⊆ V := fun _ x ↦ ⟨v x,fun b ↦ (inside b).2 x⟩
  have b : V ⊆ P.M := sdiff_subset.trans sdiff_subset
  have a : U ⊆ P.M := u.trans sdiff_subset
  have nc := ncard_sdiff_add_ncard_of_subset u
  have size : V.ncard ≤ 2*k+1 := by unfold V; unfold l at c; omega
  have dis : Disjoint (insert P.z U) V := by
    apply disjoint_left.mpr
    rintro _ (rfl|x) y
    · exact P.outside (b y)
    exact y.2 x
  have eq : insert P.z U ∩ P.M = U := by
    refine Subset.antisymm ?_ (fun _ x ↦ ⟨mem_insert_of_mem _ x,a x⟩)
    rintro _ ⟨rfl|x,y⟩
    · exact False.elim (P.outside y)
    exact x
  refine ⟨insert P.z U,V,dis,?_,mem_insert _ _,P.source_shape hk dis
    (w.trans (subset_insert _ _)) m (mem_insert _ _) ?_ ?_ ?_ ?_⟩
  · rw [insert_union,show U ∪ V = P.M \ R from union_sdiff_cancel u,union_singleton]
  · rw [localSize,eq]; unfold l at c; omega
  · rwa [localSize,inter_eq_self_of_subset_left b]
  · rw [localSize,eq,ncard_insert_of_notMem (fun x ↦ P.outside (a x))]
  · rw [localSize,inter_eq_self_of_subset_left b]

lemma take_extra (hk : 0 < k) (out : Disjoint P.M E)
    (no : P.z ∉ E) :
    ∃ A B, Disjoint A B ∧ A ∪ B = P.M ∪ E ∧ E ⊆ A ∧
      P.Regular A B ∧ P.Peace A B := by
  obtain ⟨U,w,h,s⟩ := exists_subsuperset_card_eq (n := 2*k+2) (P.wing true)
    (by rw [P.small]; omega) (by rw [P.t_size]; omega)
  let V := P.M \ U
  have a : U ⊆ P.M := h.trans sdiff_subset
  have b : V ⊆ P.M := sdiff_subset
  have v : P.W true ⊆ V := fun _ x ↦ ⟨P.sub _ x,fun y ↦ (h y).2 x⟩
  have t := ncard_sdiff_add_ncard_of_subset a
  rw [P.size,s] at t
  have c : V.ncard = 2*k+1 := by unfold V; omega
  have dis : Disjoint (U ∪ E) V := disjoint_union_left.mpr
    ⟨disjoint_sdiff_right,out.symm.mono_right b⟩
  have eq : (U ∪ E) ∩ P.M = U := by
    exact Subset.antisymm
      (fun _ x ↦ x.1.resolve_right (disjoint_left.mp out x.2))
      (fun _ x ↦ ⟨.inl x,a x⟩)
  refine ⟨U ∪ E,V,dis,?_,subset_union_right,P.regular_shape hk dis
    (w.trans subset_union_left) v ?_ (fun x ↦ P.outside (b x)) ?_ ?_⟩
  · rw [union_right_comm,show U ∪ V = P.M from union_sdiff_cancel a]
  · exact fun x ↦ x.elim (fun y ↦ P.outside (a y)) no
  · rwa [localSize,eq]
  · rwa [localSize,inter_eq_self_of_subset_left b]

lemma center_low (hk : 0 < k) (i : Bool) {B : Set G}
    (h : B ∩ P.M ⊆ P.center) : P.level i B < 1 := by
  have low : P.localSize B ≤ 2*k+1 := (ncard_le_ncard h).trans_eq P.center_size
  have no (j : Bool) : ¬ P.W j ⊆ B := by
    intro w
    obtain ⟨x,xw⟩ := (ncard_pos (toFinite (P.W j))).mp (by rw [P.small]; omega)
    apply (h (show x ∈ B ∩ P.M from ⟨w xw,P.sub j xw⟩)).2
    cases j
    · exact .inr xw
    exact .inl xw
  by_contra! b
  exact no (!i) ((P.reach_base i (P.level_low hk i low) b).resolve_left (no i)).1

end FairMany.PairBlock
