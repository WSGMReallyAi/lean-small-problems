module

public import LeanSmallProblems.FairFlowJoint

/-! The exact deletion threshold in terms of outgoing and incoming quantities. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k l : ℕ} {D : I → PairBlock G k}
  {a : I} {U : I → Set G} {q : I → I → ℕ}

def sent (k : ℕ) (q : I → I → ℕ) (j : I) := 2 * k + 1 - q j j

def need (k t r : ℕ) : ℕ :=
  if r ≤ 1 then 0
  else if 2 * k + 3 ≤ 2 * t + r then (if r = 2 then 1 else 0)
  else r + 1

variable [Fintype I]

def incoming (q : I → I → ℕ) (j : I) := (∑ i, q i j) - q j j

def Balanced (k : ℕ) (a : I) (q : I → I → ℕ) : Prop :=
  (∀ i, ∑ j, q i j = 2 * k + 1) ∧ 2 ≤ sent k q a ∧
    ∀ j, (sent k q j = 0 ∨ incoming q j = 0) ∧ incoming q j < sent k q a

open Classical in
noncomputable def threshold (k : ℕ) (a : I) (q : I → I → ℕ) :=
  (Finset.univ.erase a).sup fun j ↦ need k (sent k q a) (sent k q j)

lemma threshold_le : threshold k a q ≤ l ↔
    ∀ j, j ≠ a → need k (sent k q a) (sent k q j) ≤ l := by
  classical
  simp [threshold,Finset.sup_le_iff]

lemma need_le {t r : ℕ} : need k t r ≤ l ↔
    (2 ≤ r → r + 1 ≤ l ∨ ((l = 0 → 3 ≤ r) ∧ 2 * k + 3 ≤ 2 * t + r)) := by
  unfold need
  split
  · omega
  split
  · split <;> omega
  omega

theorem allowed_iff_budget (hk : 0 < k) :
    AllowedAt k a q l ↔ Balanced k a q ∧ threshold k a q ≤ l := by
  have col (j) : q j j ≤ ∑ i, q i j :=
    Finset.single_le_sum (f := fun i ↦ q i j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have row (rows : ∀ i, ∑ j, q i j = 2 * k + 1) (j) : q j j ≤ 2 * k + 1 :=
    (Finset.single_le_sum (f := q j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq (rows j)
  rw [threshold_le]
  constructor
  · rintro ⟨rows,h,t,w⟩
    refine ⟨⟨rows,by unfold sent; omega,?_⟩,?_⟩
    · intro j
      by_cases e : j = a
      · subst j; unfold sent incoming; omega
      obtain ⟨p,b,_⟩ := w j e
      unfold sent incoming
      omega
    intro j e
    obtain ⟨p,_,b⟩ := w j e
    have := row rows j
    rw [need_le]
    unfold sent
    omega
  rintro ⟨⟨rows,t,h⟩,cap⟩
  have m := h a
  have := col a
  unfold sent incoming at m
  unfold sent at t
  refine ⟨rows,by omega,by omega,?_⟩
  intro j e
  have := row rows j
  have := col j
  obtain ⟨p,b⟩ := h j
  have z := need_le.mp (cap j e)
  unfold sent incoming at p b
  unfold sent at z
  refine ⟨by omega,by omega,?_⟩
  omega

variable [Finite G] {b : ℕ}

/-- If the threshold exceeds k this means infeasibility throughout
the tested interval. No extrapolation above k is required. -/
theorem Family.budget_iff (d : Family D) (hk : 0 < k) (hl : l ≤ k) (hb : 0 < b) :
    (∃ U X, Network D a U ∧ Counts D U q ∧ Matches D a U X ∧ Partitioned X ∧
      Efficient (market D) X ∧ Observers b l X (contours (market D) X)) ↔
      Balanced k a q ∧ threshold k a q ≤ l :=
  (d.joint_iff hk hl hb).trans (allowed_iff_budget hk)

/-- One allocation works for all larger budgets and all observer counts,
even when the destination of every individual good is fixed. -/
theorem Network.at_minimum (u : Network D a U) (d : Family D) (hk : 0 < k)
    (c : Counts D U q) (h : Balanced k a q) (ok : threshold k a q ≤ k) :
    ∃ X, Partitioned X ∧ Efficient (market D) X ∧ Matches D a U X ∧
      ∀ l, threshold k a q ≤ l → UniformEF l (market D) X := by
  have v := (u.translate d c hk).mpr ((allowed_iff_budget hk).mpr ⟨h,le_rfl⟩)
  obtain ⟨X,p,po,m,f⟩ := u.uniform d hk ok v
  refine ⟨X,p,po,m,fun l hl j ↦ ?_⟩
  obtain ⟨E,t,n,w⟩ := f j
  exact ⟨E,t,n.trans hl,w⟩

end FairMany.PairBlock
