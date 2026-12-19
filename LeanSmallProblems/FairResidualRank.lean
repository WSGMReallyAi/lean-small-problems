module

public import LeanSmallProblems.FairBetween

/-! A group that is only partially protected can use the ordering of
its remaining demands. The same failed allocation is used for every
residual considered at a given owner. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  {u : I → Set G → R} {k t s : ℕ} {i q : I} {S : Finset I} {p : I → ℕ}
  {F : I → Set G} {M : I → I → Set G} {A : Set G}

omit [Finite I] in
/-- Any test package at most as large as the quota loses to the floor. -/
lemma Growing.OwnerRow.below (row : OwnerRow u k F i 1 (M i))
    (hu : ∀ l, StrictMono (u l)) {n : ℕ} (h : Quota (u i) k n) (c : A.ncard ≤ n) :
    u i A < u i (F i) :=
  lt_of_not_ge fun w ↦ c.not_gt (row.pays hu h w)

/-- At a designated owner outside S, charge the actual sizes of the
owner and of any one additional outsider. -/
lemma Growing.Schedule.bill (h : Schedule u k F M) (hu : ∀ l, StrictMono (u l))
    (hk : 0 < k) (test : ∀ l ∈ S, Quota (u l) k (p l))
    (out : i ∉ S) (off : q ∉ S) (ne : i ≠ q)
    (m : Nat.card G + 1 ≤ Nat.card I + k + (∑ l ∈ S, p l) + t)
    (sz : (M i i).ncard = k + s) :
    s + (M i q).ncard ≤ t + 1 := by
  classical
  let := Fintype.ofFinite I
  have base (l) := (h.row l).pays hu (quota_zero (hu l) hk) ((h.row i).base l)
  let w l := 1 + (if l = i then (M i i).ncard - 1 else 0) +
    (if l = q then (M i q).ncard - 1 else 0) + (if l ∈ S then p l else 0)
  have cost (l) : w l ≤ (M i l).ncard := by
    have := base l
    by_cases a : l = i
    · subst l; simp [w,ne,out]; omega
    by_cases b : l = q
    · subst l; simp [w,ne.symm,off]; omega
    by_cases c : l ∈ S
    · have := (h.row l).pays hu (test l c) ((h.row i).base l)
      simp [w,a,b,c]; omega
    simp [w,a,b,c]; omega
  have bound := charge (w := Set.ncard) (fun _ _ d ↦ (ncard_union_eq d).ge)
    (h.row i).part.1 cost Finset.univ univ (fun _ _ ↦ subset_univ _)
  have eq : ∑ l, (if l ∈ S then p l else 0) = ∑ l ∈ S, p l := by
    rw [← Finset.sum_filter]; simp
  have := base q
  simp only [w,Finset.sum_add_distrib,eq,ncard_univ] at bound
  simp [← Nat.card_eq_fintype_card] at bound
  omega

/-- The upper bound holds whether or not there are two outsiders. -/
lemma Growing.Schedule.depth (h : Schedule u k F M) (hu : ∀ l, StrictMono (u l))
    (hk : 0 < k) (test : ∀ l ∈ S, Quota (u l) k (p l))
    (out : i ∉ S) (m : Nat.card G + 1 ≤ Nat.card I + k + (∑ l ∈ S, p l) + t) :
    (M i i).ncard ≤ k + t := by
  classical
  let := Fintype.ofFinite I
  let w l := 1 + (if l = i then (M i i).ncard - 1 else 0) +
    (if l ∈ S then p l else 0)
  have cost (l) : w l ≤ (M i l).ncard := by
    have := (h.row l).pays hu (quota_zero (hu l) hk) ((h.row i).base l)
    by_cases a : l = i
    · subst l; simp [w,out]; omega
    by_cases c : l ∈ S
    · have := (h.row l).pays hu (test l c) ((h.row i).base l)
      simp [w,a,c]; omega
    simp [w,a,c]; omega
  have bound := charge (w := Set.ncard) (fun _ _ d ↦ (ncard_union_eq d).ge)
    (h.row i).part.1 cost Finset.univ univ (fun _ _ ↦ subset_univ _)
  have eq : ∑ l, (if l ∈ S then p l else 0) = ∑ l ∈ S, p l := by
    rw [← Finset.sum_filter]; simp
  simp only [w,Finset.sum_add_distrib,eq,ncard_univ] at bound
  simp [← Nat.card_eq_fintype_card] at bound
  omega

/-- A witness involving only one valuation. The intermediate package
C is the challenger's actual payment in the preceding row. -/
def StepDown (v : Set G → R) (k t : ℕ) (A C B : Set G) :=
  0 < A.ncard ∧ 0 < C.ncard ∧ A.ncard + C.ncard ≤ t + 1 ∧ Disjoint A C ∧
  k < B.ncard ∧ B.ncard ≤ k + t ∧ v C < v A ∧ ∀ D, D ⊂ B → v D ≤ v C

/-- If it is possible to descend at every step in a common ranking,
a counterexample cannot exist. Only the agents outside S are tested.
The empty group S is allowed. -/
theorem ranked_residuals [Nonempty I] (hu : ∀ l, StrictMono (u l))
    (hk : 2 ≤ k) (proper : ∃ i, i ∉ S) (test : ∀ l ∈ S, Quota (u l) k (p l))
    (shield : ∀ l ∈ S, t ≤ p l)
    (m : Nat.card G + 1 ≤ Nat.card I + k + (∑ l ∈ S, p l) + t)
    (w : Set G → L)
    (step : ∀ q ∉ S, ∀ A C B, StepDown (u q) k t A C B →
      ∃ D ⊆ B, D.ncard + k = B.ncard ∧ w D < w A) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  let P := {A : Set G | ∃ i ∉ S, A ⊆ M i i ∧ A.ncard + k = (M i i).ncard}
  have ne : P.Nonempty := by
    obtain ⟨i,a⟩ := proper
    have := fail_large hu (h.row i).bad
    obtain ⟨A,b,_,c⟩ := exists_subset_ncard_eq
      (show (M i i).ncard - k ≤ (M i i).ncard by omega)
    exact ⟨A,i,a,b,by omega⟩
  obtain ⟨A,⟨i,a,sub,size⟩,mn⟩ := Set.Finite.exists_minimalFor w P (by toFinite_tac) ne
  have sz : (M i i).ncard = k + A.ncard := by omega
  have := h.depth hu (by omega) test a m
  obtain ⟨q,neq,want,top,_⟩ := h.challenge hu hk sz sub rfl
  have out : q ∉ S := by
    intro b
    have c := shield q b
    exact want.not_ge (((h.row q).below (A := A) hu (test q b) (by omega)).le.trans
      ((h.row i).base q))
  have g : StepDown (u q) k t A (M i q) (M q q) := by
    have := fail_large hu (h.row i).bad
    refine ⟨by omega,(h.row q).pays hu (quota_zero (hu q) (by omega)) ((h.row i).base q),
      h.bill hu (by omega) test a out neq m sz,?_,fail_large hu (h.row q).bad,
      h.depth hu (by omega) test out m,want,top⟩
    exact disjoint_left.mpr (fun _ z y ↦ neq ((h.row i).part.1 (sub z) y))
  obtain ⟨D,d,c,r⟩ := step q out A _ _ g
  exact r.not_ge (mn ⟨q,out,d,c⟩ r.le)

end FairMany
