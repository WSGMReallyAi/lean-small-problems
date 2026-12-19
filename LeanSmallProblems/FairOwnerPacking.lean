module

public import LeanSmallProblems.FairQuota

/-! Packing obstructions from the failed allocations of different owners. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k d p : ℕ}

/-- A short package that weakly beats every k-subset of some (k+1)-set. -/
def Shortcut (v : Set G → R) (k p : ℕ) (A : Set G) :=
  A.ncard ≤ p ∧ ∃ B : Set G, B.ncard = k + 1 ∧ ∀ x ∈ B, v (B \ {x}) ≤ v A

/-- Delete any designated agent from the test. Among the others a
single packing must work simultaneously for every length p. -/
theorem owner_packing (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) (j : I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Fails u Y k (Y j) ∧
      ∀ p, ({i | i ≠ j ∧ ¬ Shortcut (u i) k p (Y i)} : Set I).ncard * p ≤ d := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨F,_,rows⟩ := owner_floors hu no
  obtain ⟨Y,hy,po,val,bad,_⟩ := rows j
  refine ⟨Y,hy,po,bad,fun p ↦ ?_⟩
  let S := {i | i ≠ j ∧ ¬ Shortcut (u i) k p (Y i)}
  let w i := 1 + (if i = j then k else 0) + (if i ∈ S then p else 0)
  have cost (i) : w i ≤ (Y i).ncard := by
    by_cases e : i = j
    · subst i
      have := fail_large hu bad
      have out : j ∉ S := fun h ↦ h.1 rfl
      simp only [w,ite_true,ite_eq_right out]; omega
    obtain ⟨X,_,_,_,b,h⟩ := rows i
    have le (D) (a : D ⊂ X i) := (h D a).trans (val i)
    by_cases a : i ∈ S
    · simp only [w,ite_eq_right e,ite_eq_left a]
      by_contra! small
      obtain ⟨B,sub,_,sz⟩ := exists_subset_ncard_eq (show k + 1 ≤ (X i).ncard from fail_large hu b)
      exact a.2 ⟨by omega,B,sz,fun x z ↦
        le _ ⟨sdiff_subset.trans sub,fun t ↦ (t (sub z)).2 rfl⟩⟩
    have := (quota_zero (hu i) hk).forces (hu i) (fail_large hu b) le
    simp only [w,ite_eq_right e,ite_eq_right a]; omega
  have bound := charge (w := Set.ncard) (fun _ _ h ↦ (ncard_union_eq h).ge)
    hy.1 cost Finset.univ univ (fun _ _ ↦ subset_univ _)
  have eq : ∑ i, (if i ∈ S then p else 0) = S.ncard * p := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [ncard_eq_toFinset_card' S]
    rw [show Finset.univ.filter (fun i ↦ i ∈ S) = S.toFinset by ext; simp]
    simp
  simp only [w,Finset.sum_add_distrib,eq,ncard_univ] at bound
  change S.ncard * p ≤ d
  simp [← Nat.card_eq_fintype_card] at bound
  omega

/-- A common bottleneck for small packages suffices. The selected agents
may share the same favourite packages, and outsiders are unrestricted. -/
theorem shortcut_bound (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d)
    {S : Set I} {H : Set G} (proper : ∃ j, j ∉ S)
    (size : d < (S.ncard - H.ncard) * p)
    (touch : ∀ i ∈ S, ∀ A, Shortcut (u i) k p A → (A ∩ H).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨j,out⟩ := proper
  obtain ⟨Y,hy,_,_,bound⟩ := owner_packing hu hk m no j
  let E := {i | i ≠ j ∧ ¬ Shortcut (u i) k p (Y i)}
  have hit (i : ↥(S \ E)) : (Y i ∩ H).Nonempty := by
    refine touch i i.property.1 _ (by_contradiction fun h ↦ i.property.2 ⟨?_,h⟩)
    exact fun e ↦ out (e ▸ i.property.1)
  choose f a using hit
  have inj : Injective f := by
    intro i l e
    exact Subtype.ext (hy.1 (a i).1 (show f i ∈ Y l by rw [e]; exact (a l).1))
  have cnt := ncard_le_ncard (show range f ⊆ H from range_subset_iff.mpr (fun i ↦ (a i).2))
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at cnt
  have := ncard_inter_add_ncard_sdiff_eq_ncard S E
  have := ncard_le_ncard (inter_subset_right (s := S) (t := E))
  exact (bound p).not_gt (size.trans_le (Nat.mul_le_mul_right p
    (show S.ncard - H.ncard ≤ E.ncard by omega)))

theorem ten_shortcuts (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    {S : Set I} {H : Set G} (proper : ∃ j, j ∉ S) (size : H.ncard + 2 ≤ S.ncard)
    (touch : ∀ i ∈ S, ∀ A, Shortcut (u i) 5 3 A → (A ∩ H).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  shortcut_bound (d := 5) hu (by omega) (by omega) proper (by omega) touch

end FairMany
