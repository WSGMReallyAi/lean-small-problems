module

public import LeanSmallProblems.FairWeaveFamily
import Mathlib.Tactic.Linarith

/-! A two-agent restart. Both protected agents may change their
packets before the other agents enter. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k d t r b : ℕ}

omit [Finite I] in
lemma improve_pair (i j : I) {A B : Set G} (a : high u i A b) (c : high u j B b)
    (dis : Disjoint A B) (x : A.ncard ≤ r) (y : B.ncard ≤ r) :
    ∃ P Q : Set G, Disjoint P Q ∧ P.ncard ≤ r ∧ Q.ncard ≤ r ∧
      high u i P b ∧ high u j Q b ∧
      ∀ D : Set G, D.ncard ≤ r → Disjoint D (P ∪ Q) →
        u i D ≤ u i P ∧ u j D ≤ u j Q := by
  let S : Set (Set G × Set G) := {z | Disjoint z.1 z.2 ∧ z.1.ncard ≤ r ∧
    z.2.ncard ≤ r ∧ u i A ≤ u i z.1 ∧ u j B ≤ u j z.2}
  let f (z : Set G × Set G) := (u i z.1,u j z.2)
  obtain ⟨⟨P,Q⟩,⟨pq,p,q,s,w⟩,opt⟩ :=
    Set.Finite.exists_maximalFor f S (toFinite _) ⟨(A,B),dis,x,y,le_rfl,le_rfl⟩
  refine ⟨P,Q,pq,p,q,fun D z ↦ (a D z).trans_le s,fun D z ↦ (c D z).trans_le w,?_⟩
  intro D h e
  constructor
  · by_contra! gain
    exact gain.not_ge (opt (j := (D,Q)) ⟨e.mono_right subset_union_right,h,q,
      s.trans gain.le,w⟩ ⟨gain.le,le_rfl⟩).1
  by_contra! gain
  exact gain.not_ge (opt (j := (P,D)) ⟨e.symm.mono_left subset_union_left,p,h,
    s,w.trans gain.le⟩ ⟨le_rfl,gain.le⟩).2

theorem restart (m : ∀ i, StrictMono (u i)) (size : Nat.card G = Nat.card I + k + d)
    (n : 3 ≤ Nat.card I) (pay : d + 1 ≤ b + r) (cost : (Nat.card I - 1) * r ≤ k)
    {i j : I} (ne : i ≠ j) {A B : Set G} (a : high u i A b) (c : high u j B b)
    (dis : Disjoint A B) (x : A.ncard ≤ r) (y : B.ncard ≤ r) : solved u k := by
  classical
  have pos : 0 < r := by
    by_contra! z
    exact (a A (by omega)).false
  obtain ⟨P,Q,pq,p,q,s,w,safe⟩ := improve_pair i j a c dis x y
  let F l := if l = i then P else if l = j then Q else ∅
  have fi : F i = P := by simp [F]
  have fj : F j = Q := by simp [F,ne.symm]
  have sep : Feasible F := by
    have h := disjoint_left.mp pq
    intro a b g e f
    unfold F at e f
    split_ifs at e f <;> grind
  have big : P.Nonempty := (ncard_pos (toFinite _)).mp
    (by_contradiction fun h ↦ (s P (by omega)).false)
  have large : Q.Nonempty := (ncard_pos (toFinite _)).mp
    (by_contradiction fun h ↦ (w Q (by omega)).false)
  have l : live F = {i,j} := by
    ext a; by_cases z : a = i
    · subst a; simp [live,fi,big]
    by_cases e : a = j
    · subst a; simp [live,fj,large]
    simp [live,F,z,e]
  have f : used F = P.ncard + Q.ncard := by
    have eq : (⋃ x, F x) = P ∪ Q := by
      ext g
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨x,z⟩
        unfold F at z; split_ifs at z <;> grind
      rintro (h|h)
      · exact ⟨i,by rwa [fi]⟩
      exact ⟨j,by rwa [fj]⟩
    rw [used,eq,ncard_union_eq pq]
  have room : used F + (Nat.card I - (live F).ncard - 1) * r ≤ k := by
    rw [f,l,ncard_pair ne]
    rw [show Nat.card I - 1 = Nat.card I - 2 - 1 + 2 by omega,Nat.add_mul] at cost
    omega
  obtain ⟨Z,V,z,uZ,old,h,rest,apart⟩ := join_stock m sep size pos room
  have zi : Z i = P := (old i (by simp [l])).trans fi
  have zj : Z j = Q := (old j (by simp [l])).trans fj
  obtain ⟨Y,y,e,v,g⟩ := extend_face m z ⟨i,by rw [uZ]; trivial⟩
  have uY := v.trans uZ
  have floor (o) (t : o ∈ live F) : b < (Y o).ncard := by
    have up := g o
    rw [l,mem_insert_iff,mem_singleton_iff] at t
    rcases t with rfl|rfl
    · rw [zi] at up
      exact lt_of_not_ge fun h ↦ (s _ h).not_ge up
    rw [zj] at up
    exact lt_of_not_ge fun h ↦ (w _ h).not_ge up
  refine ⟨Y,y,e,fun o ↦ ?_⟩
  have num := bill y uY floor o
  rw [l,ncard_pair ne,show 2 - 1 = 1 by rfl,one_mul] at num
  have room' : (Y o).ncard - k ≤ (Y o ∩ V).ncard := by
    have z' := ncard_le_ncard (show Y o \ V ⊆ Vᶜ from fun _ p ↦ p.2)
    rw [ncard_compl] at z'
    have := ncard_inter_add_ncard_sdiff_eq_ncard (Y o) V
    omega
  obtain ⟨D,aD,dD⟩ := exists_subset_card_eq room'
  have lr : D.ncard ≤ r := by omega
  have sub := aD.trans inter_subset_right
  have no : Disjoint D (P ∪ Q) := by
    apply disjoint_left.mpr
    intro x dx px
    apply (show x ∉ ⋃ i, F i from apart (sub dx))
    rcases px with hx | hx
    · exact mem_iUnion.mpr ⟨i,by rwa [fi]⟩
    exact mem_iUnion.mpr ⟨j,by rwa [fj]⟩
  refine ⟨Y o \ D,sdiff_subset,by rw [ncard_sdiff (aD.trans inter_subset_left),dD]; omega,
    fun a ↦ ?_⟩
  apply ((m a).monotone (show Y o \ (Y o \ D) ⊆ D by grind)).trans
  apply le_trans _ (g a)
  by_cases hx : a ∈ live F
  · rw [l,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · rw [zi]; exact (safe D lr no).1
    rw [zj]; exact (safe D lr no).2
  exact rest a hx _ sub lr

end FairMany.Weave
