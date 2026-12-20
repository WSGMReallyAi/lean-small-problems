module

public import LeanSmallProblems.FairSceneWidth

/-! Exact finite supplies: an upper ray and at most one isolated point. -/
@[expose] public section
namespace FairMany.Deletion
open Set
variable {I G : Type} [Fintype I] [Nonempty I] [Finite G]

def Spectrum (w : I → ℕ) (d : I × I → ℕ) (m : ℕ) :=
  ((∑ j, max 1 (w j)) ≤ m) ∨
    ((∑ j, w j) = m ∧ ∀ i, w i = 0 → ∀ j, d (i,j) = w j)

def Slots (w : I → ℕ) (d : I × I → ℕ) (X : I → Set G) :=
  (∀ j, w j ≤ (X j).ncard) ∧ ∀ i, X i = ∅ → ∀ j, d (i,j) = (X j).ncard

omit [Nonempty I] in
lemma allocate (a : I → ℕ) (e : ∑ j, a j = Nat.card G) :
    ∃ X : I → Set G, Partitioned X ∧ ∀ j, (X j).ncard = a j := by
  have f : Feasible (fun _ : I ↦ (∅ : Set G)) := fun _ _ _ h ↦ False.elim h
  obtain ⟨X,x,_,s⟩ := f.fill_sizes a (by simp) e.le
  have v : ⋃ i, X i = univ := eq_of_subset_of_ncard_le (subset_univ _) (by
    rw [ncard_univ,← x.sum_sizes]; simp_rw [s]; exact e.ge)
  exact ⟨X,⟨x,fun g ↦ mem_iUnion.mp (v.symm.subset (mem_univ g))⟩,s⟩

theorem spectrum_iff (w : I → ℕ) (d : I × I → ℕ) (bound : ∀ i j, d (i, j) ≤ w j) :
    (∃ X : I → Set G, Partitioned X ∧ Slots w d X) ↔ Spectrum w d (Nat.card G) := by
  classical
  constructor
  · rintro ⟨X,x,b,h⟩
    by_cases e : ∃ i, X i = ∅
    · obtain ⟨l,z⟩ := e
      have eq (j) : w j = (X j).ncard := le_antisymm (b j)
        ((h l z j).ge.trans (bound l j))
      right
      refine ⟨by simp_rw [eq]; exact x.sum_sizes,fun i t j ↦ ?_⟩
      rw [eq] at t ⊢
      exact h i ((ncard_eq_zero (toFinite _)).mp t) j
    push Not at e
    left
    rw [← x.sum_sizes]
    exact Finset.sum_le_sum fun j _ ↦ max_le
      ((ncard_pos (toFinite _)).mpr (e j)) (b j)
  rintro (b|⟨z,h⟩)
  · let i := Classical.arbitrary I
    let a j := max 1 (w j) + if j = i then Nat.card G - ∑ j, max 1 (w j) else 0
    have e : ∑ j, a j = Nat.card G := by
      simp [a,Finset.sum_add_distrib,Nat.add_sub_of_le b]
    obtain ⟨X,x,s⟩ := allocate a e
    refine ⟨X,x,fun j ↦ ?_,fun j t ↦ ?_⟩
    · rw [s]; unfold a; omega
    have u := s j
    rw [t,ncard_empty] at u
    unfold a at u
    omega
  obtain ⟨X,x,s⟩ := allocate w z
  refine ⟨X,x,fun j ↦ (s j).ge,fun i e j ↦ (h i ?_ j).trans (s j).symm⟩
  rw [← s,e,ncard_empty]

theorem table_supply (p : Table I) :
    (∃ X : I → Set G, Partitioned X ∧ Realizes p X) ↔
      Valid p ∧ Spectrum (fun j ↦ width (p j)) (matrix p) (Nat.card G) := by
  have test (v : Valid p) := spectrum_iff (G := G) (fun j ↦ width (p j)) (matrix p)
    (fun i j ↦ ((v.rows j).mono (subset_univ {i})).trans (v.room j).lower)
  constructor
  · rintro ⟨X,x,a⟩
    obtain ⟨v,h⟩ := (fixed_width x p).mp a
    exact ⟨v,(test v).mp ⟨X,x,h⟩⟩
  rintro ⟨v,t⟩
  obtain ⟨X,x,h⟩ := (test v).mpr t
  exact ⟨X,x,(fixed_width x p).mpr ⟨v,h⟩⟩

theorem matrix_supply (d : I × I → ℕ) :
    (∃ X : I → Set G, Partitioned X ∧ ∃ q, Realizes q X ∧ matrix q = d) ↔
      Acyclic (Graph d) ∧ Spectrum (uniform (largest d)) d (Nat.card G) := by
  have t := spectrum_iff (G := G) (uniform (largest d)) d
    (fun i j ↦ largest_le.mp (le_refl (largest d j univ)) i (mem_univ _))
  constructor
  · rintro ⟨X,x,a⟩
    have h := (fixed_matrix x d).mp a
    exact ⟨h.graph,t.mp ⟨X,x,fun j ↦ largest_le.mpr fun i _ ↦ h.cap i j,h.empty⟩⟩
  rintro ⟨v,w⟩
  obtain ⟨X,x,b,e⟩ := t.mpr w
  exact ⟨X,x,(fixed_matrix x d).mpr ⟨v,fun i j ↦ largest_le.mp (b j) i (mem_univ _),e⟩⟩

theorem uniform_supply (a : I → ℕ) :
    (∃ X : I → Set G, Partitioned X ∧ ∃ q, Realizes q X ∧ uniform q = a) ↔
      (∃ j, a j = 0) ∧
        ((∑ j, a j) = Nat.card G ∨ (∑ j, max 1 (a j)) ≤ Nat.card G) := by
  have t := spectrum_iff (G := G) a (fun y ↦ a y.2) (fun _ _ ↦ le_rfl)
  simp only [Spectrum,implies_true,and_true] at t
  constructor
  · rintro ⟨X,x,h⟩
    obtain ⟨z,b,e⟩ := (fixed_uniform x a).mp h
    exact ⟨z,(t.mp ⟨X,x,b,fun i w ↦ e ⟨i,w⟩⟩).symm⟩
  rintro ⟨z,h⟩
  obtain ⟨X,x,b,e⟩ := t.mpr h.symm
  exact ⟨X,x,(fixed_uniform x a).mpr ⟨z,b,fun ⟨i,s⟩ ↦ e i s⟩⟩

end FairMany.Deletion
