module

public import LeanSmallProblems.FairBudgetTests

/-! A vector of residual targets and independent lower bounds on the
payments of any selected subset of agents. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {K d p : I → ℕ}
  {F : I → Set G} {M : I → I → Set G} {E : I → Set G} {S : Finset I}

/-- To force depth d(i), test all potential claimants except i.
The ignored goods can depend on the owner of the contested bundle. -/
def Across (u : I → Set G → R) (K d : I → ℕ) (E : I → Set G) :=
  ∀ i q, i ≠ q → ∀ A : Set G, Disjoint A (E i) → 0 < A.ncard → A.ncard ≤ d i →
    CanPay u q A (max (K q + 1) (K q + d q + A.ncard - d i)) 1

def Reserve (u : I → Set G → R) (K d p : I → ℕ) (S : Finset I) :=
  ∀ i ∈ S, ∀ F Y, OwnerRow u (K i) F i 1 Y → K i + d i < (Y i).ncard →
    ∀ A, u i (F i) ≤ u i A → p i < A.ncard

variable [Finite I] [Finite G]

/-- Choose the largest shortfall from the desired depths. -/
theorem JointRows.vector_depth (h : JointRows u K F M)
    (hu : ∀ i, StrictMono (u i)) (size : ∀ i, (E i).ncard ≤ K i)
    (test : Across u K d E) (i : I) : K i + d i < (M i i).ncard := by
  let loss j := K j + d j + 1 - (M j j).ncard
  obtain ⟨l,_,mx⟩ := Set.Finite.exists_maximalFor loss univ (by toFinite_tac)
    (show (univ : Set I).Nonempty from ⟨i,mem_univ i⟩)
  have top (q) : loss q ≤ loss l := le_of_not_gt fun g ↦ g.not_ge (mx (mem_univ q) g.le)
  by_contra! low
  obtain ⟨q,A,⟨ne,_,cnt,want⟩,off⟩ := claim_avoiding (h.row l).bad (size l) hu
  have a := top i
  have b := top q
  unfold loss at a b
  have := fail_large hu (h.row l).bad
  have r := h.row q
  have big := fail_large hu r.bad
  obtain ⟨W,c,g⟩ := test l q ne A off (by omega) (by omega) _ r.part r.po (by omega)
  exact want.not_ge (g.trans ((r.limit W c).trans ((h.row l).base q)))

variable [Nonempty I]

/-- The payment contributions only need to be certified on S. -/
theorem vector_budget (hu : ∀ i, StrictMono (u i)) (hk : ∀ i, 0 < K i)
    (size : ∀ i, (E i).ncard ≤ K i) (test : Across u K d E)
    (pay : Reserve u K d p S) {j : I} (off : j ∉ S)
    (m : Nat.card G < Nat.card I + K j + d j + ∑ i ∈ S, p i) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y := by
  classical
  let := Fintype.ofFinite I
  by_contra no
  obtain ⟨F,M,h⟩ := joint_rows hu no
  have depth := h.vector_depth hu size test
  let w i := 1 + (if i = j then K j + d j else 0) + (if i ∈ S then p i else 0)
  have cost (i) : w i ≤ (M j i).ncard := by
    by_cases e : i = j
    · subst i
      have := depth j
      simp only [w,ite_true,ite_eq_right off]; omega
    have r := h.row i
    have v := (h.row j).base i
    by_cases a : i ∈ S
    · have high := pay i a F _ r (depth i) _ v
      simp only [w,ite_eq_right e,ite_eq_left a]; omega
    have := r.pays hu (quota_zero (hu i) (hk i)) v
    simp only [w,ite_eq_right e,ite_eq_right a]; omega
  have bound := charge (w := Set.ncard) (fun _ _ h ↦ (ncard_union_eq h).ge)
    (h.row j).part.1 cost Finset.univ univ (fun _ _ ↦ subset_univ _)
  have eq : ∑ i, (if i ∈ S then p i else 0) = ∑ i ∈ S, p i := by
    rw [← Finset.sum_filter]; simp
  simp only [w,Finset.sum_add_distrib,eq,ncard_univ] at bound
  simp [← Nat.card_eq_fintype_card] at bound
  omega

omit [Finite I] [Nonempty I] in
lemma Quota.install {i : I} {k r : ℕ} (h : Quota (u i) k r)
    (hu : StrictMono (u i)) {A : Set G} (small : A.ncard ≤ r)
    {a : ℕ} (room : k < a) : CanPay u i A a 1 := by
  intro Y part _ big
  have : ¬ ∀ D, D ⊂ Y i → u i D ≤ u i A :=
    fun z ↦ small.not_gt (h.forces hu (room.trans_le big) z)
  push Not at this
  obtain ⟨D,sub,v⟩ := this
  obtain ⟨W,w,e⟩ := reflow_trim (u := u) (b := 1) part.1 sub.1 (ncard_lt_ncard sub)
  exact ⟨W,w,by rw [e]; exact v.le⟩

omit [Finite I] [Nonempty I] in
lemma Reserve.of_pay (hu : ∀ i, StrictMono (u i))
    (test : ∀ i ∈ S, ∀ A : Set G, A.ncard ≤ p i → CanPay u i A (K i + d i + 1) 2) :
    Reserve u K d p S := by
  intro i a F Y r deep A v
  by_contra! small
  obtain ⟨W,⟨f,b,g⟩,up⟩ := test i a _ small Y r.part r.po deep
  exact (r.strict hu f b g).not_ge (v.trans up)

/-- One unrestricted owner. All remaining agents pay their quotas,
and the smallest of those quotas can be charged once more. -/
theorem quota_extra (hu : ∀ i, StrictMono (u i)) (hk : ∀ i, 0 < K i)
    (j : I) (others : ∀ i, i ≠ j → i ∈ S) (off : j ∉ S)
    {t : ℕ} (low : ∀ i ∈ S, t ≤ p i)
    (test : ∀ i ∈ S, Quota (u i) (K i) (p i))
    (m : Nat.card G < Nat.card I + K j + t + ∑ i ∈ S, p i) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y := by
  classical
  let d i := if i = j then t else 0
  have step : Across u K d (fun _ ↦ ∅) := by
    intro i q ne A _ pos cap
    have e : i = j := by
      by_contra z
      simp only [d,ite_eq_right z] at cap
      omega
    subst i
    have qi := others q ne.symm
    apply (test q qi).install (hu q) _ (by omega)
    exact cap.trans (by simpa [d] using low q qi)
  have pay : Reserve u K d p S := by
    intro i a F Y r _ A v
    exact r.pays hu (test i a) v
  exact vector_budget hu hk (by simp) step pay off (by simpa [d] using m)

/-- A uniform test on all agents except one. -/
theorem one_exempt_quota {k t : ℕ} (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (j : I) (test : ∀ i, i ≠ j → Quota (u i) k t)
    (m : Nat.card G < Nat.card I * (t + 1) + k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  let := Fintype.ofFinite I
  let S := Finset.univ.erase j
  have sum : (∑ _i ∈ S, t) + t = Nat.card I * t := by
    rw [show S = Finset.univ.erase j from rfl,
      Finset.sum_erase_add _ (fun _ ↦ t) (Finset.mem_univ j)]
    simp [Nat.card_eq_fintype_card]
  apply quota_extra (K := fun _ ↦ k) (p := fun _ ↦ t) (S := S) (t := t)
    hu (fun _ ↦ hk) j (fun i ne ↦ by simp [S,ne]) (by simp [S]) (fun _ _ ↦ le_rfl)
    (fun i a ↦ test i (Finset.mem_erase.mp a).1)
  rw [Nat.mul_succ] at m
  omega

end FairMany
