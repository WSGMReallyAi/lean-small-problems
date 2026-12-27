module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Ring

/-! # Sparse column selection and residual density

The support is a finite set of named monomials. Each carries a set of
letters. After conditioning on a letter we may retain its old support
as an overestimate. No bound on the size of the ambient alphabet is used.
-/

@[expose] public section
namespace HomSpanPeel
open Finset

variable {M A : Type*} [DecidableEq A] (cols : M → Finset A)
  {S : Finset M} {n b : ℕ}

theorem rare (size : ∀ i ∈ S, #(cols i) ≤ n)
    (big : n * b < #(S.biUnion cols)) :
    ∃ a ∈ S.biUnion cols, #({i ∈ S | a ∈ cols i}) * b ≤ #S := by
  let U := S.biUnion cols
  have sum : ∑ a ∈ U, #({i ∈ S | a ∈ cols i}) ≤ #S * n := by
    simp_rw [card_filter]
    rw [Finset.sum_comm, ← sum_const_nat (s := S) (m := n) (f := fun _ => n) (by simp)]
    refine sum_le_sum fun i hi => ?_
    rw [← card_filter]
    exact (card_le_card fun _ ha => (mem_filter.mp ha).2).trans (size i hi)
  by_contra! h
  have lt : ∑ _a ∈ U, #S < ∑ a ∈ U, #({i ∈ S | a ∈ cols i}) * b :=
    sum_lt_sum_of_nonempty (card_pos.mp (Nat.zero_le _ |>.trans_lt big)) h
  rw [sum_const, smul_eq_mul, ← Finset.sum_mul] at lt
  have z := Nat.mul_le_mul_right b sum
  rw [Nat.mul_assoc, Nat.mul_comm #S] at z
  exact lt.not_ge (z.trans (Nat.mul_le_mul_right _ big.le))

/-- The number of rounds is bounded by the support budget, even when
    the selected labels repeat in different terms. -/
theorem select (nonempty : S.Nonempty) (size : ∀ i ∈ S, #(cols i) ≤ n)
    (b : ℕ) (hb : 1 < b) :
    ∃ D : Finset A, D.card ≤ S.card ∧
      ((S.filter fun i => D ⊆ cols i).Nonempty) ∧
      #((S.filter fun i => D ⊆ cols i).biUnion cols) ≤ n*b ∧
      b^D.card * #(S.filter fun i => D ⊆ cols i) ≤ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : #(S.biUnion cols) ≤ n*b
    · exact ⟨∅, by simp, by simpa, by simpa, by simp⟩
    obtain ⟨a,ha,bound⟩ := rare cols size (lt_of_not_ge small)
    let R := S.filter fun i => a ∈ cols i
    have hr : R.Nonempty := by
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp ha
      exact ⟨i, mem_filter.mpr ⟨hi,hi'⟩⟩
    have lt : R.card < S.card :=
      (by simpa using Nat.mul_lt_mul_of_pos_left hb hr.card_pos : #R < #R * b).trans_le bound
    obtain ⟨D,hd,hn,hs,hpow⟩ := ih R
      (ssubset_iff_of_subset (filter_subset _ _) |>.mpr (by
        obtain ⟨i,hi,hni⟩ := exists_mem_notMem_of_card_lt_card lt
        exact ⟨i,hi,hni⟩)) hr (fun i hi => size i (mem_filter.mp hi).1)
    have eq : (S.filter fun i => insert a D ⊆ cols i) =
        (R.filter fun i => D ⊆ cols i) := by
      ext i
      simp [R, insert_subset_iff, and_assoc]
    have card : #(insert a D) ≤ #D + 1 := card_insert_le _ _
    refine ⟨insert a D, by omega, eq.symm ▸ hn, ?_, ?_⟩
    · rwa [eq]
    rw [eq]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < b) card)).trans ?_
    rw [pow_succ, Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right b hpow).trans bound

omit [DecidableEq A] in
/-- The derivative cannot merge two different surviving exponent records. -/
theorem remove_inj {e f d : A → ℕ} (he : d ≤ e) (hf : d ≤ f)
    (same : e - d = f - d) : e = f := by
  funext i
  have h : e i - d i = f i - d i := congrFun same i
  exact (Nat.sub_add_cancel (he i)).symm.trans
    ((congrArg (· + d i) h).trans (Nat.sub_add_cancel (hf i)))

/-- Maximise number of letters minus a positive multiple of rank.
    For a larger set of letters the gain is controlled by rank gain. -/
theorem residual {W L : Finset A} (rank : Finset A → ℕ) (h : ℕ)
    (optimal : ∀ J ⊆ W, #J + h * rank L ≤ #L + h * rank J)
    {B : Finset A} (sub : L ∪ B ⊆ W) (sep : Disjoint L B) :
    #B ≤ h * (rank (L ∪ B) - rank L) := by
  have e := optimal (L ∪ B) sub
  rw [card_union_of_disjoint sep, Nat.add_assoc] at e
  rw [Nat.mul_sub]
  omega

omit [DecidableEq A] in
theorem dim_bound {W L : Finset A} (rank : Finset A → ℕ) (h : ℕ)
    (zero : rank ∅ = 0) (sub : L ⊆ W)
    (optimal : ∀ J ⊆ W, #J + h * rank L ≤ #L + h * rank J) :
    h * rank L ≤ #W := by
  have e := optimal ∅ (empty_subset _)
  simpa [zero] using (le_trans e (by simpa [zero] using card_le_card sub : #L + h * rank ∅ ≤ #W))

/-- The shorter side can be exposed without admitting any term with fewer
    than w + (V - q) columns, provided the indicated groups have positive degree. -/
theorem exposure {V q w m l : ℕ} (small : m < V - q ∨ l < V - q)
    (enough : w + (V - q) ≤ l) : m < V - q ∧ m < l := by
  omega

/-- A natural-number form of the inequality for the final probe budget.
    There are w inexpensive probes, j degree probes, s rare probes,
    enough padding to give a nonempty test in each required group,
    and R more samples for the residual polynomial. -/
theorem budget {V q w B L j s R : ℕ} (pos : 1 ≤ B) (short : q ≤ V)
    (choice : B * V + w + (B + 1) * (B + L) ≤ (B + 1) * q)
    (picks : j ≤ B + 1) (rareBound : s ≤ V - q + L) (rest : R ≤ L) :
    w + (V - q) ≤ q ∧
      w + B * max (V - q) (j + s) + R ≤ q := by
  have decomp : B * V = B * (V - q) + B * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel short]
  rw [decomp, Nat.add_mul, Nat.add_mul  B 1 q, Nat.one_mul, Nat.one_mul,
    Nat.mul_add B B L] at choice
  have low := Nat.le_mul_of_pos_left (V - q) pos
  have hi : max (V - q) (j + s) ≤ (V - q) + (B+1) + L := by omega
  have total := Nat.mul_le_mul_left B hi
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at total
  omega

end HomSpanPeel
