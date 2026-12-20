module

public import LeanSmallProblems.FairSceneRegion

/-! The minimal uniform vectors and the minimal directed budget matrices. -/
@[expose] public section
namespace FairMany.Deletion
open Set

variable {I : Type} [Finite I]

def matrix (q : Table I) (a : I × I) := q a.2 {a.1}

def Graph (d : I × I → ℕ) (j : I) := {i | 0 < d (i,j)}

open Classical in
noncomputable def largest (d : I × I → ℕ) : Table I :=
  fun j S ↦ (toFinite S).toFinset.sup (fun i ↦ d (i,j))

lemma largest_singleton (d : I × I → ℕ) (j i : I) : largest d j {i} = d (i,j) := by
  classical
  simp [largest]

lemma largest_mono (d : I × I → ℕ) (j : I) : Monotone (largest d j) := by
  classical
  intro A B h
  unfold largest
  apply Finset.sup_le
  intro i a
  exact Finset.le_sup (f := fun x ↦ d (x,j)) (by simpa using h (Set.Finite.mem_toFinset _ |>.mp a))

lemma largest_le {j : I} {S : Set I} {a : ℕ} :
    largest d j S ≤ a ↔ ∀ i ∈ S, d (i,j) ≤ a := by
  simp [largest,Finset.sup_le_iff]

lemma largest_valid {d : I × I → ℕ} (h : Acyclic (Graph d)) : Valid (largest d) := by
  classical
  constructor
  · intro j
    refine ⟨(largest_singleton d j j).trans (Nat.eq_zero_of_not_pos (h.self j)),
      largest_mono d j,fun A B ↦ largest_le.mpr ?_⟩
    rintro i (a|a)
    · exact (largest_le.mp (le_refl (largest d j A)) i a).trans (Nat.le_add_right _ _)
    exact (largest_le.mp (le_refl (largest d j B)) i a).trans (Nat.le_add_left _ _)
  intro A a
  obtain ⟨i,b,z⟩ := h A a
  exact ⟨i,b,fun j c ↦ (largest_singleton d j i).trans (Nat.eq_zero_of_not_pos (z j c))⟩

theorem matrix_iff (d : I × I → ℕ) :
    (∃ q, Valid q ∧ matrix q = d) ↔ Acyclic (Graph d) := by
  classical
  constructor
  · rintro ⟨q,v,rfl⟩
    exact v.acyclic
  intro h
  exact ⟨largest d,largest_valid h,funext fun a ↦ largest_singleton d a.2 a.1⟩

theorem Valid.free_target [Nonempty I] {q : Table I} (v : Valid q) :
    ∃ j, uniform q j = 0 := by
  obtain ⟨r,_,_,h⟩ := v.acyclic.number_on univ
  obtain ⟨j,_,m⟩ := Set.Finite.exists_minimalFor r univ (toFinite _) univ_nonempty
  have z : support q j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i a
    have lt := h j (mem_univ _) i (mem_univ _) a
    exact lt.not_ge (m (mem_univ _) lt.le)
  refine ⟨j,?_⟩
  rw [uniform,v.reduce,z,inter_empty]
  exact Nat.eq_zero_of_le_zero (((v.rows j).mono (empty_subset {j})).trans_eq (v.rows j).own)

theorem uniform_iff [Nonempty I] (d : I → ℕ) :
    (∃ q, Valid q ∧ uniform q = d) ↔ ∃ j, d j = 0 := by
  classical
  constructor
  · rintro ⟨q,v,rfl⟩; exact v.free_target
  rintro ⟨a,z⟩
  let q : Table I := fun j S ↦ if a ∈ S then d j else 0
  refine ⟨q,⟨fun j ↦ ?_,?_⟩,funext fun j ↦ by simp [uniform,q]⟩
  · constructor
    · by_cases e : a = j
      · subst j; simp [q,z]
      simp [q,e]
    · intro A B s; unfold q; split_ifs <;> grind
    intro A B; unfold q; split_ifs <;> grind
  intro A w
  by_cases e : ∃ i ∈ A, i ≠ a
  · obtain ⟨i,b,c⟩ := e
    exact ⟨i,b,fun j _ ↦ by simp [q,Ne.symm c]⟩
  push Not at e
  obtain ⟨i,h⟩ := w
  exact ⟨i,h,fun j l ↦ by simp [q,e j l,z]⟩

variable [Nontrivial I]

theorem uniform_region (U : Set (I → ℕ)) :
    CanRegion uniform U ↔ U.Nonempty ∧ IsUpperSet U ∧ ∀ d ∈ Boundary U, ∃ j, d j = 0 := by
  simp only [region_iff,uniform_iff]

theorem matrix_region (U : Set (I × I → ℕ)) :
    CanRegion matrix U ↔ U.Nonempty ∧ IsUpperSet U ∧
      ∀ d ∈ Boundary U, Acyclic (Graph d) := by
  simp only [region_iff,matrix_iff]

end FairMany.Deletion
