module

public import LeanSmallProblems.FairOwner

/-! Lower bounds on the number of goods each agent needs at the
common floor. Only selected agents have to pass a valuation test. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k : ℕ}

/-- In every (k+1)-set there is a k-set strictly better than C.
The omitted good may depend on C. -/
def Quota (v : Set G → R) (k p : ℕ) :=
  p ≤ k ∧ ∀ C B, C.ncard = p → B.ncard = k + 1 → ∃ x ∈ B, v C < v (B \ {x})

omit [Finite I] [Nonempty I] in
lemma Quota.forces {v : Set G → R} {p : ℕ} {A B : Set G}
    (h : Quota v k p) (hv : StrictMono v) (size : k < B.ncard)
    (high : ∀ D, D ⊂ B → v D ≤ v A) : p < A.ncard := by
  by_contra! small
  have := h.1
  have := ncard_le_ncard (subset_univ B)
  obtain ⟨C,a,_,c⟩ := exists_subsuperset_card_eq (subset_univ A) small (by omega)
  obtain ⟨E,e,_,g⟩ := exists_subset_ncard_eq (show k + 1 ≤ B.ncard by omega)
  obtain ⟨x,b,w⟩ := h.2 C E c g
  have sub : E \ {x} ⊂ B := ⟨sdiff_subset.trans e,fun t ↦ (t (e b)).2 rfl⟩
  exact w.not_ge ((high _ sub).trans (hv.monotone a))

omit [Finite I] [Nonempty I] in
lemma quota_zero {v : Set G → R} (hv : StrictMono v) (hk : 0 < k) :
    Quota v k 0 := by
  refine ⟨by omega,fun C B c b ↦ ?_⟩
  obtain ⟨x,h⟩ := (ncard_pos (s := B) (by toFinite_tac)).mp (by omega)
  refine ⟨x,h,hv ?_⟩
  rw [(ncard_eq_zero (by toFinite_tac)).mp c]
  have := ncard_sdiff_singleton_of_mem h
  exact ⟨empty_subset _,fun sub ↦ by have := ncard_le_ncard sub; rw [ncard_empty] at this; omega⟩

/-- Every other agent must pay their quota in the failed allocation
of an arbitrarily designated owner outside S. -/
theorem quota_bound (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (S : Finset I) (p : I → ℕ) (proper : ∃ j, j ∉ S)
    (test : ∀ i ∈ S, Quota (u i) k (p i))
    (m : Nat.card G < Nat.card I + k + ∑ i ∈ S, p i) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  let := Fintype.ofFinite I
  by_contra no
  obtain ⟨F,_,rows⟩ := owner_floors hu no
  obtain ⟨j,out⟩ := proper
  obtain ⟨Y,hy,_,val,bad,_⟩ := rows j
  let w i := 1 + (if i = j then k else 0) + (if i ∈ S then p i else 0)
  have cost (i) : w i ≤ (Y i).ncard := by
    by_cases e : i = j
    · subst i
      have := fail_large hu bad
      simp only [w,ite_true,ite_eq_right out]; omega
    obtain ⟨X,_,_,_,b,h⟩ := rows i
    have le (D) (d : D ⊂ X i) := (h D d).trans (val i)
    by_cases a : i ∈ S
    · have := (test i a).forces (hu i) (fail_large hu b) le
      simp only [w,ite_eq_right e,ite_eq_left a]; omega
    have := (quota_zero (hu i) hk).forces (hu i) (fail_large hu b) le
    simp only [w,ite_eq_right e,ite_eq_right a]; omega
  have bound := charge (w := Set.ncard) (fun _ _ h ↦ (ncard_union_eq h).ge)
    hy.1 cost Finset.univ univ (fun _ _ ↦ subset_univ _)
  have eq : ∑ i, (if i ∈ S then p i else 0) = ∑ i ∈ S, p i := by
    rw [← Finset.sum_filter]; simp
  simp only [w,Finset.sum_add_distrib,eq,ncard_univ] at bound
  simp [← Nat.card_eq_fintype_card] at bound
  omega

/-- Two selected agents suffice. The other valuations are arbitrary
subject to strict inclusion monotonicity. -/
theorem two_quotas (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    {a b : I} (ne : a ≠ b) {p q : ℕ}
    (ha : Quota (u a) k p) (hb : Quota (u b) k q)
    (m : Nat.card G ≤ Nat.card I + k + min (k + 1) (p + q) - 1) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  by_cases n : Nat.card I ≤ 2
  · refine rim_product (d := k) hu hk le_rfl ?_ (by omega)
    intro x y le _ _
    have := Nat.mul_le_mul_right y (show x ≤ 2 by omega)
    omega
  let S : Finset I := {a,b}
  let w (i : I) := if i = a then p else q
  have proper : ∃ j, j ∉ S := by
    by_contra! all
    have h : (univ : Set I) ⊆ (S : Set I) := fun i _ ↦ all i
    have := ncard_le_ncard h
    simp [S,ne] at this
    omega
  refine quota_bound hu hk S w proper ?_ ?_
  · intro i h
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · simpa [w] using ha
    simpa [w,ne.symm] using hb
  simp [S,w,ne,ne.symm]
  omega

theorem ten_two_quotas (hu : ∀ i, StrictMono (u i)) {a b : I} (ne : a ≠ b)
    (ha : Quota (u a) 5 3) (hb : Quota (u b) 5 3)
    (m : Nat.card G ≤ Nat.card I + 10) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  two_quotas hu (by omega) ne ha hb (by omega)

end FairMany
