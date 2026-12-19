module

public import LeanSmallProblems.FairExchange

/-! Common utility floors with one failed Pareto-optimal allocation
per owner. The bundles representing the floors need not be disjoint. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k : ℕ}

def Meets (u : I → Set G → R) (F W : I → Set G) :=
  ∀ i, u i (F i) ≤ u i (W i)

/-- At each reachable failed package the owner can return something
without dropping below the floor. -/
def Refundable (u : I → Set G → R) (k : ℕ) (F : I → Set G) :=
  ∀ Y, Partitioned Y → Efficient u Y → Meets u F Y →
    ∀ j, Fails u Y k (Y j) → ∃ D, D ⊂ Y j ∧ u j (F j) ≤ u j D

omit [Finite I] [Finite G] [Nonempty I] in
lemma fail_large (hu : ∀ i, StrictMono (u i)) {Y : I → Set G} {B : Set G}
    (bad : Fails u Y k B) : k < B.ncard := by
  by_contra! c
  exact bad ⟨B,Subset.rfl,c,fun i ↦ (hu i).monotone (by simp)⟩

/-- One failed extension suffices to raise any specified coordinate. -/
lemma Refundable.raise_one (hu : ∀ i, StrictMono (u i)) {F : I → Set G}
    (ref : Refundable u k F) (yes : ∃ W, Feasible W ∧ Meets u F W)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) (i : I) :
    ∃ X, Feasible X ∧ Meets u F X ∧ u i (F i) < u i (X i) := by
  classical
  obtain ⟨W,hw,g⟩ := yes
  obtain ⟨Y,hy,full,po,val⟩ := extend hu hw
  have m : Meets u F Y := fun l ↦ (g l).trans (val l)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from
    fun e ↦ no ⟨Y,⟨hy,full⟩,po,e⟩)
  obtain ⟨D,d,v⟩ := ref Y ⟨hy,full⟩ po m j bad
  let Z l := if l = j then D else Y l
  have sub (l) : Z l ⊆ Y l := by
    unfold Z; split
    · subst l; exact d.1
    exact Subset.rfl
  have hz : Feasible Z := fun _ _ _ a b ↦ hy (sub _ a) (sub _ b)
  have base : Meets u F Z := by
    intro l
    by_cases e : l = j
    · subst l; simpa [Z] using v
    simpa [Z,e] using m l
  obtain ⟨x,a,b⟩ := not_subset.mp d.2
  have f : x ∈ Free Z := by
    intro l p
    have e := hy (sub l p) a
    exact b (by simpa [Z,e] using p)
  obtain ⟨X,hx,w,gain,_⟩ := boost hz hu {i} (by
    rw [ncard_singleton]; exact (ncard_pos (by toFinite_tac)).mpr ⟨x,f⟩)
  exact ⟨X,hx,fun l ↦ (base l).trans (w l),(base i).trans_lt (gain i rfl)⟩

/-- Every agent, with no exceptions, owns a failed package somewhere
above the very same floor. Its best proper part attains that floor. -/
theorem owner_floors (hu : ∀ i, StrictMono (u i))
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F, Refundable u k F ∧ ∀ i, ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧
      Fails u Y k (Y i) ∧ (∀ D, D ⊂ Y i → u i D ≤ u i (F i)) := by
  classical
  let val (F : I → Set G) i := u i (F i)
  let S := {F | Refundable u k F ∧ ∃ W, Feasible W ∧ Meets u F W}
  have init : (fun _ ↦ ∅) ∈ S := by
    refine ⟨?_,_,show Feasible (fun _ : I ↦ (∅ : Set G)) by simp [Feasible],fun _ ↦ le_rfl⟩
    intro Y _ _ _ j bad
    have := fail_large hu bad
    obtain ⟨x,p⟩ := (ncard_pos (s := Y j) (by toFinite_tac)).mp (by omega)
    exact ⟨∅,⟨empty_subset _,fun h ↦ h p⟩,le_rfl⟩
  obtain ⟨F,⟨ref,yes⟩,mx⟩ := Set.Finite.exists_maximalFor val S (by toFinite_tac) ⟨_,init⟩
  refine ⟨F,ref,fun i ↦ ?_⟩
  obtain ⟨X,hx,w,g⟩ := Refundable.raise_one hu ref yes no i
  obtain ⟨A,h,minimal⟩ := Set.Finite.exists_minimalFor (u i)
    {A | u i (F i) < u i A} (by toFinite_tac) ⟨X i,g⟩
  change u i (F i) < u i A at h
  have least (B) (b : u i (F i) < u i B) : u i A ≤ u i B :=
    le_of_not_gt fun a ↦ a.not_ge (minimal b a.le)
  let H l := if l = i then A else F l
  have inc : val F ≤ val H := by
    intro l; by_cases e : l = i
    · subst l; simpa [H,val] using h.le
    simp [H,val,e]
  have att : Meets u H X := by
    intro l; by_cases e : l = i
    · subst l; simpa [H] using least _ g
    simpa [H,e] using w l
  have fail : ¬ Refundable u k H := by
    intro p
    have z := mx (j := H) ⟨p,X,hx,att⟩ inc i
    exact h.not_ge (by simpa [H,val] using z)
  unfold Refundable at fail
  push Not at fail
  obtain ⟨Y,hy,po,v,j,bad,strict⟩ := fail
  have base : Meets u F Y := fun l ↦ (inc l).trans (v l)
  obtain ⟨D,d,p⟩ := ref Y hy po base j bad
  have e : j = i := by
    by_contra z
    exact (strict D d).not_ge (by simpa [H,z] using p)
  subst j
  refine ⟨Y,hy,po,base,bad,fun B b ↦ le_of_not_gt fun y ↦ ?_⟩
  exact (strict B b).not_ge (by simpa [H] using least B y)

end FairMany.Growing
