module

public import LeanSmallProblems.FairLadderRate

/-! Joint sufficient conditions, with heterogeneous budgets and an
optional starting test using the worst bundle of size k+1. -/
@[expose] public section
namespace FairMany.Ladder
open Set Growing Front Ceiling Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H : I → Set G} {K p : I → ℕ} {i j : I} {s t k : ℕ}

/-- Both conditions are necessary at every simultaneous price vector. -/
structure Fits [Fintype I] (K p : I → ℕ) (m : ℕ) : Prop where
  second : ∀ i, ∃ j, j ≠ i ∧ Nat.card I + K i + (∑ l, p l) + p j ≤ m + p i
  third : ∀ i j, i ≠ j → m ≤ Nat.card I + K i + K j → ∃ l ∈ others i j,
    Nat.card I + K i + (∑ l, p l) + p l ≤ m + p i ∨
    Nat.card I + K j + (∑ l, p l) + p l ≤ m + p j

variable [Fintype I] [Nonempty I]

lemma Fits.sum (a : Fits (fun _ ↦ k) p t) : Nat.card I + k + ∑ l, p l ≤ t := by
  obtain ⟨i,_,z⟩ := Set.Finite.exists_minimalFor p univ (by toFinite_tac) univ_nonempty
  obtain ⟨j,_,c⟩ := a.second i
  have d : p i ≤ p j := le_of_not_gt fun g ↦ g.not_ge (z (mem_univ j) g.le)
  omega

variable [Finite G]

theorem fits (hu : ∀ i, StrictMono (u i)) (hk : ∀ i, 0 < K i)
    (n : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y)
    (a : Ready u (failures u K) one F) (d : ∀ i, Price u K F i (p i)) :
    Fits K p (Nat.card G) := by
  obtain ⟨_,e⟩ := endpoint hu (all_valid u K) (by intro Y i _; exact Nat.zero_lt_one)
    a (blocked (all_valid u K) n F)
  have r := e.rate hu d
  exact ⟨e.rows.bound hu r,fun _ _ ↦ e.pair hu hk n r⟩

theorem budget (hu : ∀ i, StrictMono (u i)) (hk : ∀ i, 0 < K i)
    (d : ∀ i, Price u K (fun _ ↦ ∅) i (p i)) (h : ¬ Fits K p (Nat.card G)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y := by
  by_contra n
  exact h (fits hu hk n (seed_budget hu (all_valid u _) fun _ _ _ ↦
    Nat.succ_le_succ (Nat.zero_le _)) d)

omit [Fintype I] [Nonempty I] [Finite G] in
lemma binding_start (b : Binding u k F)
    (q : ∀ i, ∀ z, ∀ A : Set G, A.ncard = k + 1 → u i {z} ≤ u i A) :
    ∀ i, Quiet u F i := by
  intro i z
  obtain ⟨A,v,_,e⟩ := b.active i
  exact (q i z A v).trans e.le

theorem start (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (q : ∀ i, ∀ z, ∀ A : Set G, A.ncard = k + 1 → u i {z} ≤ u i A)
    (d : ∀ F, Binding u k F → (∀ i, Quiet u F i) →
      ∀ i, Price u (fun _ ↦ k) F i (p i)) (h : ¬ Fits (fun _ ↦ k) p (Nat.card G)) :
    Solution u k := by
  by_contra n
  obtain ⟨F,b⟩ := obstruction hu hk n
  have t := binding_start b q
  have a := b.toBase.recover hu t
  exact h (fits hu (fun _ ↦ hk) n ⟨b.att,fun i Y y p m e ↦ a Y y p m i e⟩ (d F b t))

omit [Fintype I] [Nonempty I] in
theorem Price.chain (hu : ∀ i, StrictMono (u i)) (q : ∀ i, Quiet u F i)
    (z : 2 ≤ t) (test : ∀ s, 1 ≤ s → s < t → ∀ i, Quota (u i) (k + s) (s + 1)) :
    ∀ i, Price u (fun _ ↦ k) F i t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    have e : t - 1 + 1 = t := by omega
    have a := test (t - 1) (by omega) (by omega) i
    rw [e] at a
    by_cases w : t - 1 = 1
    · refine Price.seed (s := t - 1) ?_ a
      intro j _ B x
      by_cases h : B = ∅
      · rw [h]; exact (hu j).monotone (empty_subset _)
      have l := (ncard_pos (by toFinite_tac)).mpr (ne_empty_iff_nonempty.mp h)
      obtain ⟨b,rfl⟩ := ncard_eq_one.mp (show B.ncard = 1 by omega)
      exact q j b
    exact Price.raise (s := t - 1) (fun j _ ↦ ih _ (by omega) (by omega)
      (fun s b c ↦ test s b (by omega)) j) a

omit [Fintype I] in
/-- Uniform version. No constraint on the relative ranking of singletons
and k-sets is needed, even in the first round. -/
theorem chain [Finite I] (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (q : ∀ i, ∀ z, ∀ A : Set G, A.ncard = k + 1 → u i {z} ≤ u i A)
    (z : 2 ≤ t) (test : ∀ s, 1 ≤ s → s < t → ∀ i, Quota (u i) (k + s) (s + 1))
    (m : Nat.card G < Nat.card I + k + Nat.card I * t) : Solution u k := by
  let := Fintype.ofFinite I
  refine start (p := fun _ ↦ t) hu hk q (fun _ _ g ↦ Price.chain hu g z test) ?_
  intro a
  have b := a.sum
  simp [← Nat.card_eq_fintype_card] at b
  omega

omit [Fintype I] in
theorem unlimited [Finite I] (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (q : ∀ i, ∀ z, ∀ A : Set G, A.ncard = k + 1 → u i {z} ≤ u i A)
    (test : ∀ s, 1 ≤ s → ∀ i, Quota (u i) (k + s) (s + 1)) : Solution u k := by
  refine chain (t := Nat.card G + 2) hu hk q (by omega) (fun s a _ ↦ test s a) ?_
  have := Nat.le_mul_of_pos_left (Nat.card G + 2) (Nat.card_pos (α := I))
  omega

end FairMany.Ladder
