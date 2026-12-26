module

public import LeanSmallProblems.FairCeilingTest

/-! Protect a group at their personal thresholds, and first optimize
everyone else. If the group cannot account for a failure, each such
panel supplies an outsider whose stock funds the next threshold. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X : I → Set G} {D : Set I} {i j : I} {k : ℕ}

def Quiet (u : I → Set G → R) (F : I → Set G) (i : I) :=
  ∀ z, u i {z} ≤ u i (F i)

structure Group (u : I → Set G → R) (F : I → Set G) (k : ℕ) (D : Set I) : Prop where
  att : attainable u F
  pos : ∀ i, u i ∅ < u i (F i)
  cap : ∀ i ∈ D, Enough u F i (k + 1)
  quiet : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Quiet u F i

lemma Group.ne (b : Group u F k D) (m : Meets u F X) (i : I) : (X i).Nonempty := by
  by_contra! e
  exact (b.pos i).not_ge (e ▸ m i : u i (F i) ≤ u i ∅)

lemma all_small (hu : ∀ i, StrictMono (u i)) (c : (X j).ncard ≤ k) :
    ¬ Fails u X k (X j) :=
  fun n ↦ n ⟨X j,Subset.rfl,c,fun i ↦ (hu i).monotone (by simp)⟩

variable [Finite G]

omit [Finite G] in
lemma leave_one (hu : ∀ i, StrictMono (u i)) {z : G} (e : (X j).ncard ≤ k + 1)
    (x : z ∈ X j) (s : Safe u X {z}) : ¬ Fails u X k (X j) :=
  fun n ↦ n ⟨X j \ {z},sdiff_subset,by rw [ncard_sdiff_singleton_of_mem x]; omega,
    s.down (fun i ↦ (hu i).monotone) (by grind)⟩

lemma Group.single (b : Group u F k D) (hu : ∀ i, StrictMono (u i))
    (x : Panel u F Dᶜ X) (d : j ∈ D) (e : k < (X j).ncard)
    (z : G) (w : z ∈ X j) : Safe u X {z} := by
  intro i
  by_cases r : i = j
  · subst i
    exact (hu j).monotone (singleton_subset_iff.mpr w)
  by_cases a : i ∈ D
  · exact (b.quiet i a j d r z).trans (x.base i)
  by_contra! n
  have v := price hu x (j := j) (notMem_compl_iff.mpr d) a (b.cap _ d)
    (singleton_subset_iff.mpr w) n
  rw [ncard_singleton] at v
  have := (ncard_pos (by toFinite_tac)).mpr (b.ne x.base i)
  omega

variable [Finite I]

lemma Group.small (b : Group u F k D) (hu : ∀ i, StrictMono (u i))
    (x : Panel u F Dᶜ X) (a : Dᶜ.Nonempty) (d : j ∈ D) : (X j).ncard ≤ k + 1 := by
  by_contra! h
  obtain ⟨B,r,s⟩ := exists_subset_card_eq h.le
  have l : B ⊂ X j := ⟨r,fun p ↦ h.not_ge ((ncard_le_ncard p).trans s.le)⟩
  exact (x.outside hu a (notMem_compl_iff.mpr d) l).not_ge
    (b.cap _ d B s ⟨X,x.part.1,r,fun i _ ↦ x.base i⟩)

lemma Group.protect (b : Group u F k D) (hu : ∀ i, StrictMono (u i))
    (x : Panel u F Dᶜ X) (a : Dᶜ.Nonempty) (d : j ∈ D) : ¬ Fails u X k (X j) := by
  by_cases c : (X j).ncard ≤ k
  · exact all_small hu c
  obtain ⟨z,w⟩ := b.ne x.base j
  exact leave_one hu (b.small hu x a d) w (b.single hu x d (lt_of_not_ge c) z w)

lemma Group.outside (b : Group u F k D) (hu : ∀ i, StrictMono (u i))
    (x : Panel u F Dᶜ X) (a : Dᶜ.Nonempty) (n : ¬ Solution u k) :
    ∃ j ∉ D, Fails u X k (X j) := by
  obtain ⟨j,y⟩ := not_forall.mp (show ¬ UniformEF k u X from fun e ↦ n ⟨X,x.part,x.po,e⟩)
  exact ⟨j,fun d ↦ b.protect hu x a d y,y⟩

/-- Given any proper protected group, a failure frees k goods
with every protected bundle held fixed. -/
theorem Group.release [Nonempty I] (b : Group u F k D) (hu : ∀ i, StrictMono (u i))
    (n : ¬ Solution u k) (a : Dᶜ.Nonempty) :
    ∃ W, Feasible W ∧ (∀ i, (W i).Nonempty) ∧ (∀ i ∈ D, u i (F i) ≤ u i (W i)) ∧
      k ≤ (Free W).ncard := by
  obtain ⟨X,x⟩ := Front.panel hu b.att Dᶜ
  obtain ⟨j,g,y⟩ := b.outside hu x a n
  have c := fail_large hu y
  obtain ⟨z,t⟩ := b.ne x.base j
  obtain ⟨W,⟨w,r,v⟩,q⟩ := reflow_trim (u := u) (b := k) x.part.1
    (singleton_subset_iff.mpr t) (by rw [ncard_singleton]; omega)
  have m (i) (d : i ≠ j) := (x.base i).trans (v i d)
  refine ⟨W,w,?_,fun i d ↦ m i fun e ↦ g (e ▸ d),r⟩
  intro i
  by_cases e : i = j
  · simp [e,q]
  by_contra! h
  exact (b.pos i).not_ge (h ▸ m i e : u i (F i) ≤ u i ∅)

end FairMany.Ceiling
