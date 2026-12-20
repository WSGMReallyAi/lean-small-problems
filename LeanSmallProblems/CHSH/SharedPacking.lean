module
public import LeanSmallProblems.CHSH.SharedPeel
public import LeanSmallProblems.CHSH.SharedBatch

/-! # Sharing an edge budget among the reports of a joint question

For an unordered conflict an amount x i j is split between its two
endpoints in each test. Different tests may use different splits.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Packing
variable {V : Type*} [DecidableEq V]

def Pays (H : Finset V) (a : V → ℝ) (x y : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ y i j) ∧
  (∀ i ∈ H, ∀ j ∈ H, i ≠ j → y i j + y j i = x i j) ∧
  ∀ i ∈ H, ∑ j ∈ H.erase i, y i j ≤ a i

/-- Split the weight between the endpoints, breaking ties equally. -/
def debit (a : V → ℝ) (x : V → V → ℝ) (i j : V) : ℝ :=
  if a i < a j then 0 else if a j < a i then x i j else x i j / 2

omit [DecidableEq V] in
lemma split_edge {x : V → V → ℝ} (sym : ∀ i j, x i j = x j i)
    (a : V → ℝ) (i j : V) : debit a x i j + debit a x j i = x i j := by
  unfold debit
  rw [sym j i]
  split_ifs <;> linarith

theorem bounded_rank {H : Finset V} {a : V → ℝ} {e : V → V → ℝ} {k : ℕ}
    (hk : 0 < k) (size : H.card ≤ k + 1) (pos : ∀ i, 0 ≤ a i)
    (nonneg : ∀ i j, 0 ≤ e i j) (sym : ∀ i j, e i j = e j i)
    (pair : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → e i j ≤ max (a i) (a j)) :
    let x := fun i j => e i j / (k : ℝ)
    Pays H a x (debit a x) := by
  intro x
  have kr : 0 < (k : ℝ) := by exact_mod_cast hk
  have xp (i j : V) : 0 ≤ x i j := div_nonneg (nonneg i j) kr.le
  refine ⟨fun i j => ?_, fun i _ j _ _ => split_edge (x := x) ?_ a i j, ?_⟩
  · unfold debit
    split_ifs <;> linarith [xp i j]
  · intro i j
    exact congrArg (fun u => u / (k : ℝ)) (sym i j)
  · intro i hi
    have step (j : V) (hj : j ∈ H.erase i) : debit a x i j ≤ a i / (k : ℝ) := by
      obtain ⟨ne, inH⟩ := mem_erase.mp hj
      unfold debit
      split
      · exact div_nonneg (pos i) kr.le
      next h =>
        have le := pair i hi j inH ne.symm
        rw [max_eq_left (le_of_not_gt h)] at le
        have z : x i j ≤ a i / (k : ℝ) := div_le_div_of_nonneg_right le kr.le
        split <;> linarith [xp i j]
    refine (sum_le_sum step).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have card : (H.erase i).card ≤ k := by rw [card_erase_of_mem hi]; omega
    have le : ((H.erase i).card : ℝ) ≤ k := by exact_mod_cast card
    exact (mul_le_mul_of_nonneg_right le (div_nonneg (pos i) kr.le)).trans_eq
      (mul_div_cancel₀ _ kr.ne')

theorem sum_edges {H S : Finset V} {a : V → ℝ} {x y : V → V → ℝ}
    (ok : Pays H a x y) (sub : S ⊆ H) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, x i j) ≤ 2 * ∑ i ∈ S, a i := by
  let z i j := if j = i then 0 else y i j
  have bound : ∑ i ∈ S, ∑ j ∈ S, z i j ≤ ∑ i ∈ S, a i := by
    refine sum_le_sum fun i hi => ?_
    rw [← add_sum_erase _ _ hi, show z i i = 0 by simp [z], zero_add]
    have e : ∑ j ∈ S.erase i, z i j = ∑ j ∈ S.erase i, y i j :=
      sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [e]
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i sub)
      fun j _ _ => ok.1 i j).trans (ok.2.2 i (sub hi))
  have row (i : V) (hi : i ∈ S) :
      ∑ j ∈ S.erase i, x i j = ∑ j ∈ S, (z i j + z j i) := by
    rw [← add_sum_erase S _ hi, show z i i = 0 by simp [z], zero_add, zero_add]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨ne, hj⟩ := mem_erase.mp hj
    simpa only [z, ite_eq_right ne, ite_eq_right ne.symm] using
      (ok.2.1 i (sub hi) j (sub hj) ne.symm).symm
  rw [sum_congr rfl row]
  simp only [sum_add_distrib]
  have sw : ∑ i ∈ S, ∑ j ∈ S, z j i = ∑ j ∈ S, ∑ i ∈ S, z j i := sum_comm
  linarith

/-- When a pair conflicts, charge its loss in the proportions of its split.
An upper bound suffices even if the two possible arrows co-occur. -/
lemma paid_edge {p q d D t x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 < d) (hD : 0 < D) (h1 : p * d ≤ x) (h2 : q * d ≤ x)
    (h : t ^ 2 ≤ D) (hy : 0 ≤ y) :
    d / D * (p + q) * (t ^ 2 / 2) * (y / x) ≤ y := by
  by_cases hz : x = 0
  · simpa [hz] using hy
  have hx := (mul_nonneg hp hd.le).trans h1
  exact (mul_le_mul_of_nonneg_right (Peel.guard hp hq hd hD h1 h2 h)
    (div_nonneg hy hx)).trans_eq (mul_div_cancel₀ _ hz)

end CHSH.Quantum.Shared.Packing
