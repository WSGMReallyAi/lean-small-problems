module

public import LeanSmallProblems.FairDouble

/-! Combining quotas and singleton orders at the n + 2k line. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  [Nonempty I] {u : I → Set G → R} {k : ℕ} {S : Finset I} {p : I → ℕ}

/-- The selected agents need not share any order. Outside S only
singleton comparisons matter. -/
theorem single_order_quota (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (proper : ∃ i, i ∉ S) (test : ∀ l ∈ S, Quota (u l) k (p l))
    (shield : ∀ l ∈ S, 2 ≤ p l)
    (m : Nat.card G ≤ Nat.card I + k + (∑ l ∈ S, p l) + 1)
    (w : G → L)
    (ord : ∀ i ∉ S, ∀ x y, u i {x} < u i {y} → w x < w y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  let score (A : Set G) : WithBot L := if a : A.Nonempty then ↑(w a.choose) else ⊥
  refine short_order hu hk proper test shield (by omega : Nat.card G + 1 ≤
    Nat.card I + k + (∑ l ∈ S, p l) + 2) 1 le_rfl score ?_
  intro i h A B a b lt
  have nb : B.Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    lt.not_ge ((hu i).monotone (by simp [e]))
  by_cases na : A.Nonempty
  · have sa : {na.choose} = A := eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr na.choose_spec) (by rwa [ncard_singleton])
    have sb : {nb.choose} = B := eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr nb.choose_spec) (by rwa [ncard_singleton])
    have cmp := ord i h na.choose nb.choose (by rwa [sa,sb])
    simpa [score,na,nb]
  simp [score,na,nb]

/-- At equality with one less unit of slack, each outsider may rank
up to k goods below x despite their being at least as high as x in w. -/
theorem sparse_inversions (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (proper : ∃ i, i ∉ S) (test : ∀ l ∈ S, Quota (u l) k (p l))
    (shield : ∀ l ∈ S, 1 ≤ p l)
    (m : Nat.card G ≤ Nat.card I + k + ∑ l ∈ S, p l)
    (w : G → L)
    (ord : ∀ i ∉ S, ∀ x, {y | w x ≤ w y ∧ u i {y} < u i {x}}.ncard ≤ k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  let score (A : Set G) : WithBot L := if a : A.Nonempty then ↑(w a.choose) else ⊥
  have eq (x) : score {x} = ↑(w x) := by
    have h := singleton_nonempty x
    have e : h.choose = x := h.choose_spec
    simp [score,h,e]
  refine ranked_residuals hu hk proper test shield (by omega) score ?_
  rintro i out A C B ⟨a,b,c,_,large,small,g,top⟩
  obtain ⟨x,rfl⟩ := ncard_eq_one.mp (show A.ncard = 1 by omega)
  have find : ∃ y ∈ B, w y < w x := by
    by_contra! z
    apply large.not_ge
    refine (ncard_le_ncard ?_).trans (ord i out x)
    intro y h
    have sub : {y} ⊂ B := ⟨singleton_subset_iff.mpr h,fun t ↦ by
      have := ncard_le_ncard t; rw [ncard_singleton] at this; omega⟩
    exact ⟨z y h,(top _ sub).trans_lt g⟩
  obtain ⟨y,mem,lt⟩ := find
  exact ⟨{y},singleton_subset_iff.mpr mem,by rw [ncard_singleton]; omega,
    by rw [eq,eq]; simpa⟩

/-- A single quota of k-1, with common singleton comparisons only
among the remaining agents. -/
theorem one_quota (hu : ∀ i, StrictMono (u i)) (hk : 3 ≤ k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (a : I) (test : Quota (u a) k (k - 1))
    (w : G → L) (ord : ∀ i, i ≠ a → ∀ x y, u i {x} < u i {y} → w x < w y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  by_cases e : ∃ i, i ≠ a
  · refine single_order_quota (S := {a}) (p := fun _ ↦ k - 1) hu (by omega)
      (by simpa) ?_ (fun _ _ ↦ by omega) ?_ w ?_
    · intro i h; rwa [Finset.mem_singleton.mp h]
    · rw [Finset.sum_singleton]; omega
    exact fun i h ↦ ord i (by simpa using h)
  refine ⟨fun _ ↦ univ,⟨?_,fun x ↦ ⟨a,mem_univ x⟩⟩,?_,?_⟩
  · intro i j _ _ _
    exact (by_contradiction fun p ↦ e ⟨i,p⟩ : i = a).trans
      (by_contradiction fun p ↦ e ⟨j,p⟩ : j = a).symm
  · exact fun _ _ _ i ↦ (hu i).monotone (subset_univ _)
  exact fun _ ↦ ⟨∅,empty_subset _,by simp,fun i ↦ (hu i).monotone (subset_univ _)⟩

end FairMany
