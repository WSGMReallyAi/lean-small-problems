module

public import LeanSmallProblems.FairShieldSerial

/-! A non-improved observation group pays part of the deletion cost:
all but at most one outside member must occupy distinct goods off stock. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I]
  {u : I → Set G → R} {L t k q : ℕ} {V : Set G} {X Y Z : I → Set G}

lemma triple_size (x : Feasible X) (l : live X = univ)
    (size : Nat.card G = Nat.card I + q) {i j p : I} (ij : i ≠ j) (ip : i ≠ p) (jp : j ≠ p) :
    (X i).ncard + ((X j).ncard + (X p).ncard) ≤ q + 3 := by
  classical
  have a := spent (J := {i,j,p}) x
  have e : (⋃ z, if z ∈ ({i,j,p} : Set I) then X z else ∅) = X i ∪ (X j ∪ X p) := by
    ext g
    simp only [mem_iUnion,mem_ite_empty_right,mem_insert_iff,mem_singleton_iff,mem_union]
    grind
  have d : Disjoint (X j) (X p) := disjoint_left.mpr fun _ r s ↦ jp (x r s)
  have f : Disjoint (X i) (X j ∪ X p) := disjoint_left.mpr fun _ r s ↦
    s.elim (fun b ↦ ij (x r b)) (fun b ↦ ip (x r b))
  rw [used,e,ncard_union_eq f,ncard_union_eq d,l,ncard_sdiff (subset_univ _),ncard_univ,
    ncard_insert_of_notMem (by simp [ij,ip]),ncard_pair jp] at a
  omega

lemma stock_count {b : ℕ} (x : Feasible X) (j : I) (S : Set I) (off : j ∉ S)
    (one : {i ∈ S | X i ⊆ V}.ncard ≤ b)
    (stock : Nat.card G + b ≤ V.ncard + k + S.ncard) :
    (X j).ncard - k ≤ (X j ∩ V).ncard := by
  classical
  let D := {i ∈ S | ¬ X i ⊆ V}
  have large : S.ncard ≤ D.ncard + b := by
    have eq : S \ D = {i ∈ S | X i ⊆ V} := by ext; simp [D]
    have c := ncard_sdiff_add_ncard_of_subset (show D ⊆ S from fun _ p ↦ p.1)
    rw [eq] at c
    omega
  have count : D.ncard ≤ (Vᶜ \ X j).ncard := by
    by_cases b : Nonempty G
    · let := b
      choose! f e h using fun i (r : i ∈ D) ↦ not_subset.mp r.2
      apply ncard_le_ncard_of_injOn f
      · exact fun i r ↦ ⟨h i r,fun p ↦ off (x (e i r) p ▸ r.1)⟩
      intro i r l t eq
      exact x (e i r) (eq.symm ▸ e l t)
    have eq : D = ∅ := eq_empty_of_forall_notMem fun i p ↦ p.2 fun g _ ↦
      False.elim (b ⟨g⟩)
    simp [eq]
  have a := ncard_inter_add_ncard_sdiff_eq_ncard Vᶜ (X j)
  rw [ncard_compl,inter_comm,← Set.sdiff_eq] at a
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (X j) V
  have v := ncard_le_card V
  omega

lemma stock_room (x : Feasible X) (j : I) (S : Set I) (off : j ∉ S)
    (one : {i ∈ S | X i ⊆ V}.ncard ≤ 1)
    (stock : Nat.card G + 1 ≤ V.ncard + k + S.ncard) :
    (X j).ncard - k ≤ (X j ∩ V).ncard := by
  exact stock_count x j S off one stock

def wide (k r : ℕ) (u : I → Set G → R) (Y : I → Set G) :=
  ∀ X, Feasible X → live X = univ → ∀ j (O : Set I), r ≤ (O \ {j}).ncard →
    ¬ Pass u X j O k → ∃ i ∈ O, u i (X i) < u i (Y i)

theorem guards.wide {r : ℕ} (m : ∀ i, StrictMono (u i)) (h : guards u Z V L)
    (size : Nat.card G = Nat.card I + q) (cap : q + 1 ≤ k + L)
    (stock : Nat.card G + 1 ≤ V.ncard + k + r)
    {a : I} (ht : 2 ≤ t) (le : t ≤ L)
    (first : ∀ A : Set G, A.ncard < t → u a A < u a (Z a))
    (rest : ∀ i ≠ a, ∀ A ⊆ V, A.ncard < L → u i A < u i (Z i))
    (up : ∀ i, u i (Z i) ≤ u i (Y i)) : Joint.wide k r u Y := by
  classical
  intro X x l j O width bad
  by_contra! miss
  have big : k < (X j).ncard := by
    by_contra! b
    exact bad ⟨_,Subset.rfl,b,fun i _ ↦ (m i).monotone (by simp)⟩
  have bound (i) (p : i ∈ O) (c : X i ⊆ V) : (if i = a then t else L) ≤ (X i).ncard := by
    split
    · subst i
      exact le_of_not_gt fun z ↦ (first _ z).not_ge ((up a).trans (miss a p))
    · rename_i ne
      exact le_of_not_gt fun z ↦ (rest i ne _ c z).not_ge ((up i).trans (miss i p))
  have one : {i ∈ O \ {j} | X i ⊆ V}.ncard ≤ 1 := by
    apply ncard_le_one_iff_subsingleton.mpr
    intro i p w e
    by_contra ne
    have v := triple_size x l size (show i ≠ j from p.1.2) ne (show j ≠ w from Ne.symm e.1.2)
    have f := bound i p.1.1 p.2
    have g := bound w e.1.1 e.2
    split_ifs at f g <;> first | omega | grind
  have room := stock_room x j (O \ {j}) (by simp) one (by omega : Nat.card G + 1 ≤
    V.ncard + k + (O \ {j}).ncard)
  obtain ⟨i,p,t'⟩ := h.hit m size cap up x l j O bad big room
  exact t'.not_ge (miss i p)

end FairMany.Atlas.Joint
