module

public import LeanSmallProblems.FairCritical

/-! The unmodified goals and completely unrestricted partial allocations.
Several minimal groups may exist for the same goals. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {U : I → Set (Set G)} {D : Set I}

/-- For every partial allocation and every disjoint menu there is a
deficient subset inside D. No baseline is imposed. -/
def CommonGap (U : I → Set (Set G)) (D : Set I) :=
  ∀ W, Feasible W → ∀ B : Set G → Set G, (∀ x, B x ⊆ Free W) → Feasible B →
    ∃ A ⊆ D ∩ {i | W i ∉ U i},
      (Neighbors (fun i x ↦ W i ∪ B x ∈ U i) A).ncard < A.ncard

def GroupGoals (U : I → Set (Set G)) (D : Set I) (i : I) := {A | i ∈ D → A ∈ U i}

omit [Nonempty I] in
theorem commonGap_iff : CommonGap U D ↔ ¬ Attain (GroupGoals U D) := by
  constructor
  · rintro gap ⟨X,hx,v⟩
    obtain ⟨A,sub,c⟩ := gap X hx (fun _ ↦ ∅) (fun _ ↦ empty_subset _) (by simp [Feasible])
    obtain ⟨i,y⟩ := (ncard_pos (by toFinite_tac)).mp (Nat.zero_lt_of_lt c)
    exact (sub y).2 (v i (sub y).1)
  intro no W hw B stock dis
  by_contra! hall
  apply no
  refine supplement_thresholds hw stock dis ?_
  intro A sub
  have inc : A ⊆ D ∩ {i | W i ∉ U i} := by
    intro i a
    exact ⟨by_contradiction fun h ↦ sub a (fun p ↦ False.elim (h p)),
      fun p ↦ sub a (fun _ ↦ p)⟩
  refine (hall A inc).trans (ncard_le_ncard ?_)
  rintro x ⟨i,a,t⟩
  exact ⟨i,a,fun _ ↦ t⟩

/-- For a minimal group there are two kinds of witnesses. One meets the
original goals on the rest of the group. A second family shares a single
relaxed threshold vector with exact utility cuts. -/
theorem commonGap_minimal (hu : ∀ i, StrictMono (u i)) (up : Upper u U)
    (no : ¬ Attain U) :
    ∃ D T, CommonGap U D ∧ (∀ E, E ⊂ D → ¬ CommonGap U E) ∧
      Frontier u (fun _ ↦ univ) (GroupGoals U D) T ∧
      (∀ E, CommonGap T E ↔ D ⊆ E) ∧
      ∀ i ∈ D, ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Y i ∉ U i ∧
        ∀ j ∈ D, j ≠ i → Y j ∈ U j := by
  have init : CommonGap U univ := commonGap_iff.mpr (by
    rintro ⟨X,hx,v⟩
    exact no ⟨X,hx,fun i ↦ v i (mem_univ _)⟩)
  obtain ⟨D,h,mn⟩ := Set.Finite.exists_minimalFor id {D | CommonGap U D}
    (by toFinite_tac) ⟨univ,init⟩
  change CommonGap U D at h
  have minimal (E) (e : E ⊂ D) : ¬ CommonGap U E := fun g ↦ e.2 (mn g e.1)
  have upper : Upper u (GroupGoals U D) := fun i A B w g p ↦ up i A B (w p) g
  obtain ⟨T,f⟩ := frontier_exists hu (L := fun _ ↦ univ)
    (fun _ _ _ _ _ ↦ mem_univ _) upper (fun _ ↦ subset_univ _) (commonGap_iff.mp h)
  let K := CriticalAgents (fun _ ↦ univ) T
  have iff (E) : CommonGap T E ↔ K ⊆ E := by
    unfold K; rw [f.hall_iff E]
    exact ⟨fun a W hw _ ↦ a W hw,fun a W hw ↦ a W hw (fun _ ↦ mem_univ _)⟩
  have sub : K ⊆ D := by
    rintro i ⟨A,_,n⟩
    by_contra p
    exact n (f.hi i (fun g ↦ False.elim (p g)))
  have rev : D ⊆ K := by
    apply mn (j := K) _ sub
    apply commonGap_iff.mpr
    rintro ⟨X,hx,v⟩
    apply f.impossible
    refine ⟨X,hx,fun i ↦ ?_⟩
    by_contra n
    exact n (f.hi i (fun _ ↦ v i ⟨_,mem_univ _,n⟩))
  refine ⟨D,T,h,minimal,f,fun E ↦ by rw [iff E,Subset.antisymm sub rev],?_⟩
  intro i a
  have ok : Attain (GroupGoals U (D \ {i})) := by
    by_contra n
    exact minimal _ ⟨sdiff_subset,fun t ↦ (t a).2 rfl⟩ (commonGap_iff.mpr n)
  obtain ⟨X,hx,v⟩ := ok
  obtain ⟨Y,hy,full,po,g⟩ := extend hu hx
  have rest (j) (b : j ∈ D) (e : j ≠ i) := up j _ _ (v j ⟨b,e⟩) (g j)
  refine ⟨Y,⟨hy,full⟩,po,fun p ↦ commonGap_iff.mp h ⟨Y,hy,?_⟩,rest⟩
  intro j b
  by_cases e : j = i
  · rwa [e]
  exact rest j b e


/-- No allocation preconditions, and the original goals are kept in
the first test. The minimal group has at least two agents. -/
theorem Limited.all_menus {Z : I → Set G} {k d r : ℕ} {P : Set G}
    (hz : Limited u Z 2) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z) (enough : (Free Z).ncard + d ≤ P.ncard + k) :
    ∃ D T, 2 ≤ D.ncard ∧ CommonGap (Goals u Z P r) D ∧
      (∀ E, E ⊂ D → ¬ CommonGap (Goals u Z P r) E) ∧
      Frontier u (fun _ ↦ univ) (GroupGoals (Goals u Z P r) D) T ∧
      (∀ E, CommonGap T E ↔ D ⊆ E) ∧
      ∀ i ∈ D, ∃ Y, Partitioned Y ∧ Efficient u Y ∧ ¬ Protected u Z P r i (Y i) ∧
        ∀ j ∈ D, j ≠ i → Protected u Z P r j (Y j) := by
  obtain ⟨_,f,_⟩ := hz.critical hu m dk hr three no sub enough
  have n : ¬ Attain (Goals u Z P r) := by
    rintro ⟨X,hx,v⟩
    exact f.impossible ⟨X,hx,fun i ↦ f.hi i (v i)⟩
  obtain ⟨D,T,g,h,w,z,p⟩ := commonGap_minimal hu (goals_upper u Z P r) n
  refine ⟨D,T,?_,g,h,w,z,p⟩
  have other (i : I) : ∃ j ∈ D, j ≠ i := by
    by_contra! same
    have := hz.two_stock m
    have := hz.cap i
    have := (ncard_pos (by toFinite_tac)).mpr (hz.ne i)
    have := ncard_le_ncard (sdiff_subset (s := Big Z) (t := {i}))
    obtain ⟨X,hx,v,b,top,_⟩ := reserve_one (r := r) hz.toGood hu i (by omega) (by omega) (by omega)
    refine commonGap_iff.mp g ⟨X,hx,?_⟩
    intro j a
    rw [same j a]
    exact ⟨v i,b i,fun A e c ↦ top A (e.trans (sub.trans subset_union_left)) c.le⟩
  obtain ⟨q⟩ := ‹Nonempty I›
  obtain ⟨i,a,_⟩ := other q
  obtain ⟨j,b,e⟩ := other i
  exact (one_lt_ncard (by toFinite_tac)).mpr ⟨j,b,i,a,e⟩

end FairMany.Growing
