module

public import LeanSmallProblems.FairPoolPrice

/-! A pair supplied with two common goods can send out central items
while keeping both members above the minimum private size. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] (P : PairBlock G k) {A B S : Set G}

def Quiet (C A B : Set G) :=
  1 ≤ P.rank C true A ∧ 1 ≤ P.rank C false B ∧
    P.rank C true B < P.rank C true A ∧ P.rank C false A < P.rank C false B

def Shape (C S : Set G) :=
  (P.M ⊆ S ∧ Disjoint S C) ∨
    ((S ∩ C).ncard = 2 ∧ S ⊆ P.M ∪ C ∧ P.M \ S ⊆ P.center ∧
      2 * k + 4 ≤ (S ∩ P.M).ncard ∧ (S ∩ P.M).ncard ≤ 4 * k + 2)

lemma selected {x : G} (sep : Disjoint P.M C) (h : x ∈ C) (a : A ⊆ P.M) :
    P.localSize (insert x A) = A.ncard ∧ (insert x A).ncard = A.ncard + 1 ∧
      (insert x A ∩ C).ncard = 1 := by
  have out : x ∉ P.M := fun t ↦ disjoint_left.mp sep t h
  have eq : insert x A ∩ P.M = A := by
    refine Subset.antisymm ?_ (fun _ t ↦ ⟨.inr t,a t⟩)
    rintro _ ⟨rfl|t,b⟩
    · exact False.elim (out b)
    exact t
  have tok : insert x A ∩ C = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem_insert _ _,h⟩)
    intro y t
    exact (mem_insert_iff.mp t.1).resolve_right (fun q ↦ disjoint_left.mp sep (a q) t.2)
  rw [localSize,eq,ncard_insert_of_notMem (fun t ↦ out (a t)),tok,ncard_singleton]
  exact ⟨rfl,rfl,rfl⟩

lemma shape_split (hk : 0 < k) (z : P.z ∈ C) (sep : Disjoint P.M C) (ok : P.Shape C S) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ P.Quiet C A B ∧ P.Retains C A B ∧
      (S.ncard ≤ 6 * k + 3 → P.Priced C A B) := by
  rcases ok with ⟨m,h⟩|⟨two,sub,central,lo,hi⟩
  · have no : P.z ∉ S \ P.M := fun t ↦ disjoint_left.mp h t.1 z
    obtain ⟨A,B,d,u,_,r,p⟩ := P.take_extra hk disjoint_sdiff_right no
    rw [union_sdiff_cancel m] at u
    have a := h.mono_left (subset_union_left.trans u.subset)
    have b := h.mono_left (subset_union_right.trans u.subset)
    refine ⟨A,B,d,u,?_,P.retain_regular z r a b,
      fun small ↦ P.price_regular hk z sep r a b (by rwa [← ncard_union_eq d,u])⟩
    unfold Quiet
    simp only [P.rank_empty _ a,P.rank_empty _ b]
    exact p
  have wing (i) : P.W i ⊆ S ∩ P.M := by
    intro t w
    refine ⟨?_,P.sub i w⟩
    by_contra n
    have := (central ⟨P.sub i w,n⟩).2
    cases i <;> exact this (by simp [w])
  obtain ⟨L,R,d,un,w,v,m⟩ := P.wings_split true wing (n := (S ∩ P.M).ncard / 2)
    (by omega) (by omega)
  have l := subset_union_left.trans (un.subset.trans inter_subset_right)
  have r := subset_union_right.trans (un.subset.trans inter_subset_right)
  have sum := congrArg Set.ncard un
  rw [ncard_union_eq d] at sum
  obtain ⟨x,y,ne,pair⟩ := ncard_eq_two.mp two
  have hx : x ∈ C := (show x ∈ S ∩ C by simp [pair]).2
  have hy : y ∈ C := (show y ∈ S ∩ C by simp [pair]).2
  have dis : Disjoint (insert x L) (insert y R) := by
    apply disjoint_left.mpr
    rintro t (a|a) (b|b)
    · exact ne (a.symm.trans b)
    · exact disjoint_left.mp sep (r b) (a.symm ▸ hx)
    · exact disjoint_left.mp sep (l a) (b.symm ▸ hy)
    exact disjoint_left.mp d a b
  have eq : insert x L ∪ insert y R = S := by
    have t : (S ∩ P.M) ∪ (S ∩ C) = S := by
      rw [← inter_union_distrib_left,inter_eq_self_of_subset_left sub]
    rw [pair,← un] at t
    rw [insert_union,union_insert]
    simpa only [union_insert,union_empty,union_singleton] using t
  obtain ⟨a,u,c⟩ := P.selected sep hx l
  obtain ⟨b,t,e⟩ := P.selected sep hy r
  have wa := w.trans (subset_insert x _)
  have wb := v.trans (subset_insert y _)
  have left := P.rank_three hk true wa ((ncard_pos (toFinite _)).mp (by omega :
    0 < (insert x L ∩ C).ncard)) (by omega)
  have right := P.rank_three hk false wb ((ncard_pos (toFinite _)).mp (by omega :
    0 < (insert y R ∩ C).ncard)) (by omega)
  refine ⟨_,_,dis,eq,⟨by omega,by omega,?_,?_⟩,P.retain_double z sep left right (by omega)
    (by omega) (by omega) (by omega) (by unfold used; omega),
    fun _ ↦ P.price_double z sep left right (by omega) (by omega) (by omega) (by omega)
      (by unfold used; omega)⟩
  · exact (P.rank_cross hk true dis wa (by omega)).trans_eq left.symm
  exact (P.rank_cross hk false dis.symm wb (by omega)).trans_eq right.symm

end FairMany.PairBlock
