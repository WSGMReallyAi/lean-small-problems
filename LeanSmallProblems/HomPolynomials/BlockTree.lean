module
public import LeanSmallProblems.HomPolynomials.Dictionary

/-! # Local certificates for a tree of blocks

Finite arithmetic and sparse tests used in notes/hom-block-tree.md.
The graph decompositions and their tensor implementation are separate arguments.
-/
@[expose] public section
namespace HomBlockTree
open Finset
variable {I A E K : Type*}

/-- A vector of charges detects all non-forced subsets when its coordinates
can separately witness them. Here i indexes a local subset with its vertex. -/
theorem parallel (forced : I → Prop) (val : E → I → A) (z : A)
    (sound : ∀ e i, forced i → val e i = z)
    (witness : ∀ i, ¬ forced i → ∃ e, val e i ≠ z) (i : I) :
    (∀ e, val e i = z) ↔ forced i := by
  refine ⟨fun h => ?_,fun h e => sound e i h⟩
  by_contra hn
  obtain ⟨e,he⟩ := witness i hn
  exact he (h e)

/-- Reported zero sets must be unions of the reported groups. Testing
only the true fibres already rules out splitting a true group. -/
theorem refines (real : I → A) (reported : I → E) (zero : Set I → Prop)
    (forced : ∀ a, zero {i | real i = a})
    (consistent : ∀ U, zero U → ∀ i j, reported i = reported j → i ∈ U → j ∈ U)
    {i j : I} (h : reported i = reported j) : real i = real j :=
  Eq.symm (consistent _ (forced (real i)) i j h rfl)

/-- On the lowest possible zero-set layer all reports are faithful.
The lower bound must be taken over all graphs in the support. -/
theorem faithful (s : Finset I) (real report : I → Finset E) (m : ℕ)
    (sub : ∀ i ∈ s, real i ⊆ report i)
    (lower : m ≤ ∑ i ∈ s, (real i).card)
    (level : ∑ i ∈ s, (report i).card ≤ m) :
    ∀ i ∈ s, real i = report i := by
  intro i hi
  by_contra ne
  have lt := card_lt_card (show real i ⊂ report i from
    ⟨sub i hi,fun h => ne (Subset.antisymm (sub i hi) h)⟩)
  exact (sum_lt_sum (fun j hj => card_le_card (sub j hj)) ⟨i,hi,lt⟩).not_ge
    (level.trans lower)

/-- A feasible trunk contains the heavy blocks. Counting once more at the
minimum recovers the whole trunk, simultaneously for all possible roots. -/
theorem trunk (heavy selected : Finset I) (m : ℕ) (sub : heavy ⊆ selected)
    (lower : m ≤ heavy.card) (level : selected.card ≤ m) :
    heavy = selected :=
  eq_of_subset_of_card_le sub (level.trans lower)

/-- Every incidence but one at each nonroot vertex points towards a child
block. A forest with this many incoming edges must be one tree, with one
parent per block. -/
theorem parents (s : Finset I) (p : I → ℕ) (components : ℕ)
    (pos : 0 < components) (h : ∀ i ∈ s, 1 ≤ p i)
    (balance : (∑ i ∈ s, p i) + components = s.card + 1) :
    components = 1 ∧ ∀ i ∈ s, p i = 1 := by
  have le : s.card ≤ ∑ i ∈ s, p i := by
    simpa using sum_le_sum h
  refine ⟨by omega,fun i hi => ?_⟩
  by_contra ne
  have lt : s.card < ∑ i ∈ s, p i := by
    simpa using sum_lt_sum h ⟨i,hi,lt_of_le_of_ne (h i hi) (Ne.symm ne)⟩
  omega

/-- Summing internal antisymmetric transfers leaves no net supply. -/
theorem cancel (s : Finset I) (f : I → I → ℤ)
    (skew : ∀ i ∈ s, ∀ j ∈ s, f i j = -f j i) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
  have e : (∑ i ∈ s, ∑ j ∈ s, f i j) = -(∑ i ∈ s, ∑ j ∈ s, f i j) := by
    conv => rhs; rw [sum_comm,← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by
      rw [← sum_neg_distrib]
      exact sum_congr rfl (skew i hi)
  omega

/-- Unit loads and bounded discharge imply the capacity bound. -/
theorem capacity (s : Finset I) (f : I → I → ℤ) (a : I → ℤ) (b : ℕ)
    (skew : ∀ i ∈ s, ∀ j ∈ s, f i j = -f j i)
    (eq : ∀ i ∈ s, (∑ j ∈ s, f i j) + a i = 1)
    (bound : ∑ i ∈ s, a i ≤ (b : ℤ)) :
    s.card ≤ b := by
  have h := sum_congr (s₁ := s) rfl eq
  rw [sum_add_distrib,cancel s f skew,zero_add] at h
  simp at h
  omega

/-- A nonempty group must have at least one sink, without any a priori
bound on the actual size of the group. -/
theorem sink (s : Finset I) (ne : s.Nonempty) (f : I → I → ℤ) (a : I → ℤ)
    (skew : ∀ i ∈ s, ∀ j ∈ s, f i j = -f j i)
    (eq : ∀ i ∈ s, (∑ j ∈ s, f i j) + a i = 1) :
    ∃ i ∈ s, 0 < a i := by
  by_contra! h
  have z := capacity s f a 0 skew eq (by simpa using sum_nonpos h)
  exact (card_pos.mpr ne).not_ge z

open Classical HomDictionary in
/-- A dictionary on only logarithmically many sites, with a second,
possibly much smaller bound for private tests. -/
theorem twoBounds [Field K] [DecidableEq I]
    (s : Finset (I → A)) (ne : s.Nonempty) (c : (I → A) → K)
    (nz : ∀ x ∈ s, c x ≠ 0)
    (t : Finset E) (P : E → I → Finset A) (d k : ℕ) (hd : 0 < d) (cost : t.card ≤ 2 ^ k)
    (cover : ∀ x ∈ s, ∃ e ∈ t, ∀ i, x i ∈ P e i)
    (size : ∀ e ∈ t, ∀ i, (P e i).card ≤ d)
    (cheap : I → (A → K) → Prop) (det : Sparse (2 * d) cheap) :
    ∃ L : Finset I, 2 ^ L.card ≤ s.card ∧ ∃ J ⊆ L, J.card ≤ k ∧
      ∃ g : I → A → K, (∀ i ∈ L \ J, cheap i (g i)) ∧
        ∑ x ∈ s, c x * ∏ i ∈ L, g i (x i) ≠ 0 := by
  obtain ⟨w,hw,L,small,sep⟩ := HomWords.isolate s ne
  obtain ⟨i,_⟩ | h := (show (∃ i : I, True) ∨ ¬ (∃ i : I, True) from Classical.em _)
  · let f := fun i a => if a = w i then (1 : K) else 0
    have hit : ∑ x ∈ s, c x * ∏ i ∈ L, f i (x i) ≠ 0 := by
      rw [sum_eq_single_of_mem w hw]
      · simpa [f] using nz w hw
      intro x hx hne
      have bad : ¬ ∀ j ∈ L, x j = w j := fun a => hne (sep x hx a)
      push Not at bad
      obtain ⟨j,hj,hneq⟩ := bad
      rw [prod_eq_zero hj (show f j (x j) = 0 from ite_eq_right hneq),mul_zero]
    refine ⟨L,small,compress (w i) s L c f hit t P d k hd cost ?_ ?_ cheap det⟩
    · intro x hx
      obtain ⟨e,he,h⟩ := cover x hx
      exact ⟨e,he,fun j _ => h j⟩
    · exact fun e he j _ => size e he j
  · have empty : L = ∅ := eq_empty_iff_forall_notMem.mpr fun i _ => h ⟨i,trivial⟩
    subst L
    refine ⟨∅,small,∅,Subset.rfl,by simp,fun _ _ => 1,by simp,?_⟩
    rw [sum_eq_single_of_mem w hw]
    · simpa using nz w hw
    exact fun x hx hne => (hne (sep x hx (by simp))).elim

end HomBlockTree
