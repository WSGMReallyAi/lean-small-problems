module

public import LeanSmallProblems.FairRates

/-! Joint counting at common floors. Deletion budgets depend on the
target bundle. Each observer can be protected by a different argument. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {K : I → ℕ} {H : Set G} {t k : ℕ} {i : I}

/-- A short package can be installed, allowing arbitrary changes to
the other bundles. The value of the short package suffices. -/
def CanPay (u : I → Set G → R) (i : I) (A : Set G) (a b : ℕ) :=
  ∀ Y, Partitioned Y → Efficient u Y → a ≤ (Y i).ncard →
    ∃ W, Reflow u Y i b W ∧ u i A ≤ u i (W i)

/-- One spare at the diagonal, two one step above it. -/
def Protects (u : I → Set G → R) (i : I) (H : Set G) (k t : ℕ) :=
  ∀ A : Set G, Disjoint A H → A.ncard ≤ t →
    CanPay u i A (k + A.ncard) 1 ∧ CanPay u i A (k + t + 1) 2

variable [Finite G] {F : I → Set G} {M : I → I → Set G}

structure JointRows (u : I → Set G → R) (K : I → ℕ) (F : I → Set G)
    (M : I → I → Set G) : Prop where
  row : ∀ j, OwnerRow u (K j) F j 1 (M j)

/-- Minimize the residual size, not the original bundle size. -/
lemma JointRows.depth [Finite I] (h : JointRows u K F M)
    (hu : ∀ i, StrictMono (u i)) (size : ∀ i, H.ncard ≤ K i)
    (test : ∀ i, Protects u i H (K i) t) (i : I) :
    K i + t < (M i i).ncard := by
  let s j := (M j j).ncard - K j
  obtain ⟨l,_,mn⟩ := Set.Finite.exists_minimalFor s univ (by toFinite_tac)
    (show (univ : Set I).Nonempty from ⟨i,mem_univ i⟩)
  have least (q) : s l ≤ s q := le_of_not_gt fun g ↦ g.not_ge (mn (mem_univ q) g.le)
  by_contra! little
  obtain ⟨q,A,cl,off⟩ := claim_avoiding (h.row l).bad (size l) hu
  obtain ⟨_,_,count,want⟩ := cl
  have a := least i
  have b := least q
  unfold s at a b
  have r := h.row q
  have := fail_large hu r.bad
  obtain ⟨W,c,g⟩ := (test q A off (by omega)).1 _ r.part r.po (by omega)
  exact want.not_ge (g.trans ((r.limit W c).trans ((h.row l).base q)))

lemma JointRows.price (h : JointRows u K F M) (hu : ∀ i, StrictMono (u i))
    (test : Protects u i H (K i) t) (depth : K i + t < (M i i).ncard)
    (j : I) : t < tier H t (M j i) := by
  by_contra! low
  obtain ⟨off,small⟩ := tier_le_iff.mp low
  have r := h.row i
  obtain ⟨W,⟨a,b,c⟩,g⟩ := (test (M j i) (disjoint_left.mpr (fun _ p ↦ off p)) small).2
    _ r.part r.po depth
  exact (r.strict hu a b c).not_ge (((h.row j).base i).trans g)

variable [Finite I] [Nonempty I]

theorem joint_rows (hu : ∀ i, StrictMono (u i))
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ F M, JointRows u K F M := by
  obtain ⟨F,_,rows⟩ := reflow_at (r := fun _ ↦ 1) hu (by simp) (by simp) no
  choose M h using rows
  exact ⟨F,M,⟨h⟩⟩

/-- Every row pays for the entire population and its own budget.
Each exceptional good can discount at most one payment. -/
theorem joint_obstruction (hu : ∀ i, StrictMono (u i))
    (size : ∀ i, H.ncard ≤ K i) (test : ∀ i, Protects u i H (K i) t)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) (j : I) :
    Nat.card I * (t + 1) + K j ≤ Nat.card G + t * H.ncard := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨F,M,h⟩ := joint_rows hu no
  have depth := h.depth hu size test
  have cost (i) : t + 1 + (if i = j then K j else 0) ≤ tier H t (M j i) := by
    by_cases e : i = j
    · subst i
      have := depth j
      simp only [ite_true,tier]
      omega
    rw [ite_eq_right e,add_zero]
    exact h.price hu (test i) (depth i) j
  have z := charge (tier_super H t) (h.row j).part.1 cost Finset.univ univ
    (fun _ _ ↦ subset_univ _)
  simpa [Finset.sum_add_distrib,tier,Nat.card_eq_fintype_card] using z

theorem joint_budget (hu : ∀ i, StrictMono (u i))
    (size : ∀ i, H.ncard ≤ K i) (test : ∀ i, Protects u i H (K i) t) (j : I)
    (m : Nat.card G + t * H.ncard < Nat.card I * (t + 1) + K j) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y := by
  by_contra no
  exact m.not_ge (joint_obstruction hu size test no j)

end FairMany
