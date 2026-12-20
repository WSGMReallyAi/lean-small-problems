module

public import LeanSmallProblems.FairSceneBudget

/-! On a prescribed partition, arbitrary singleton demands can always be
realized at their least possible joint demands. -/
@[expose] public section
namespace FairMany.Deletion
open Set
variable {I G : Type} [Finite I] [Finite G] {X : I → Set G}
  {d : I × I → ℕ} {q : Table I}

lemma Valid.least (v : Valid q) : largest (matrix q) ≤ q := by
  intro j S
  exact largest_le.mpr fun i m ↦ (v.rows j).mono (singleton_subset_iff.mpr m)

structure Compatible (d : I × I → ℕ) (X : I → Set G) : Prop where
  graph : Acyclic (Graph d)
  cap : ∀ i j, d (i,j) ≤ (X j).ncard
  empty : ∀ i, X i = ∅ → ∀ j, d (i,j) = (X j).ncard

lemma Realizes.compatible (x : Partitioned X) (a : Realizes q X) :
    Compatible (matrix q) X := by
  obtain ⟨v,K,f⟩ := (fixed_iff x).mp a
  refine ⟨v.acyclic,fun i j ↦ ?_,fun i z j ↦ ?_⟩
  · exact (f.size j {i}).ge.trans (ncard_le_ncard (f.sub _ _))
  rw [matrix,← f.size,Subset.antisymm (f.sub _ _) (f.empty i z j {i} rfl)]

theorem Compatible.realize (h : Compatible d X) (x : Partitioned X) :
    Realizes (largest d) X := by
  have b (j S) : largest d j S ≤ (X j).ncard := largest_le.mpr fun i _ ↦ h.cap i j
  choose K sub size using fun j S ↦ exists_subset_card_eq (b j S)
  refine (fixed_iff x).mpr ⟨largest_valid h.graph,K,sub,size,fun j D _ ↦ largest_le.mpr ?_,?_⟩
  · rintro i ⟨S,a,e⟩
    exact (largest_le.mp (size j S).ge i a).trans (ncard_le_ncard e)
  intro i z j S a
  have le := largest_le.mp (size j S).ge i a
  rw [h.empty i z j] at le
  exact (eq_of_subset_of_ncard_le (sub j S) le).symm.subset

theorem fixed_matrix (x : Partitioned X) (d : I × I → ℕ) :
    (∃ q, Realizes q X ∧ matrix q = d) ↔ Compatible d X := by
  constructor
  · rintro ⟨q,a,rfl⟩; exact a.compatible x
  exact fun h ↦ ⟨_,h.realize x,funext fun a ↦ largest_singleton d a.2 a.1⟩

variable [Nonempty I]

theorem fixed_uniform (x : Partitioned X) (a : I → ℕ) :
    (∃ q, Realizes q X ∧ uniform q = a) ↔
    (∃ j, a j = 0) ∧ (∀ j, a j ≤ (X j).ncard) ∧
      ((∃ i, X i = ∅) → ∀ j, a j = (X j).ncard) := by
  classical
  constructor
  · rintro ⟨q,h,rfl⟩
    obtain ⟨v,K,f⟩ := (fixed_iff x).mp h
    refine ⟨v.free_target,fun j ↦ (f.size j univ).ge.trans (ncard_le_ncard (f.sub _ _)),?_⟩
    rintro ⟨i,z⟩ j
    rw [uniform,← f.size,Subset.antisymm (f.sub _ _) (f.empty i z _ _ (mem_univ _))]
  rintro ⟨⟨l,z⟩,cap,empty⟩
  let d (y : I × I) := if a y.1 = 0 then a y.2 else 0
  have c : Compatible d X := by
    constructor
    · intro U u
      by_cases h : ∃ i ∈ U, a i ≠ 0
      · obtain ⟨i,b,m⟩ := h
        exact ⟨i,b,fun j _ ↦ by simp [Graph,d,m]⟩
      push Not at h
      obtain ⟨i,b⟩ := u
      exact ⟨i,b,fun j w ↦ by simp [Graph,d,h j w]⟩
    · intro i j; unfold d; split
      · exact cap _
      exact Nat.zero_le _
    intro i t j
    have e := empty ⟨i,t⟩
    simp [d,e,t]
  refine ⟨_,c.realize x,funext fun j ↦ le_antisymm (largest_le.mpr ?_) ?_⟩
  · intro i _; simp [d]; split <;> simp
  have le := largest_le.mp (le_refl (largest d j univ)) l (mem_univ _)
  simpa [d,z,uniform] using le

end FairMany.Deletion
