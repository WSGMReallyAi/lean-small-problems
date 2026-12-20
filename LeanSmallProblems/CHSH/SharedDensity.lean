module
public import LeanSmallProblems.CHSH.SharedPacking

/-! # Density for prediction tests with a different budget at each setting

We count ordered pairs. For every set of size at least k, the bound obtained
by averaging the k-subsets is attained by a single matrix, simultaneously.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Density
variable {V : Type*} [DecidableEq V]

def edges (x : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, x i j

lemma delete_mass (a : V → ℝ) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, a j = (S.card - 1 : ℝ) * ∑ j ∈ S, a j := by
  rw [sum_congr (s₂ := S) (g := fun i => (∑ j ∈ S, a j) - a i) rfl
    (fun i hi => sum_erase_eq_sub hi), sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

lemma delete_edges (x : V → V → ℝ) (diag : ∀ i, x i i = 0) (S : Finset V) :
    ∑ i ∈ S, edges x (S.erase i) = (S.card - 2 : ℝ) * edges x S := by
  have one (i : V) (hi : i ∈ S) : edges x (S.erase i) =
      edges x S - (∑ j ∈ S, x i j) - ∑ j ∈ S, x j i := by
    unfold edges
    have h : ∑ j ∈ S.erase i, ∑ l ∈ S.erase i, x j l =
        ∑ j ∈ S.erase i, ((∑ l ∈ S, x j l) - x j i) :=
      sum_congr rfl fun j _ => sum_erase_eq_sub hi
    rw [h, sum_sub_distrib, sum_erase_eq_sub hi, sum_erase_eq_sub hi, diag, sub_zero]
  rw [sum_congr rfl one, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    sum_comm (f := fun i j => x j i)]
  unfold edges
  ring

omit [DecidableEq V] in
theorem average (x : V → V → ℝ) (diag : ∀ i, x i i = 0) (a : V → ℝ)
    {k : ℕ} (hk : 2 ≤ k) (S : Finset V) (size : k ≤ S.card)
    (ok : ∀ T ⊆ S, T.card = k → edges x T ≤ 2 * ∑ j ∈ T, a j) :
    (k - 1 : ℝ) * edges x S ≤ 2 * (S.card - 1 : ℝ) * ∑ j ∈ S, a j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.card = k
    · rw [e, mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ok S (Subset.refl _) e) (by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)
    have step (i : V) (hi : i ∈ S) :
        (k - 1 : ℝ) * edges x (S.erase i) ≤
          2 * (S.card - 2 : ℝ) * ∑ j ∈ S.erase i, a j := by
      have u := ih (S.erase i) (erase_ssubset hi) (by rw [card_erase_of_mem hi]; omega)
        (fun T sub => ok T (sub.trans (erase_subset _ _)))
      rw [card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one] at u
      convert u using 2
      ring
    have h := sum_le_sum step
    rw [← mul_sum, ← mul_sum, delete_edges x diag, delete_mass] at h
    have : (2 : ℝ) < S.card := by exact_mod_cast (show 2 < S.card by omega)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr this)
    linarith

def spread (a : V → ℝ) (k : ℕ) (i j : V) : ℝ :=
  if i = j then 0 else (a i + a j) / (k - 1 : ℝ)

theorem attain (a : V → ℝ) (k : ℕ) (S : Finset V) :
    edges (spread a k) S = 2 * (S.card - 1 : ℝ) * (∑ i ∈ S, a i) / (k - 1 : ℝ) := by
  have one (i : V) (hi : i ∈ S) : ∑ j ∈ S, spread a k i j =
      ((S.card - 1 : ℝ) * a i + ∑ j ∈ S.erase i, a j) / (k - 1 : ℝ) := by
    rw [← sum_erase_add _ _ hi, show spread a k i i = 0 by simp [spread], add_zero]
    have eq : ∑ j ∈ S.erase i, spread a k i j =
        ∑ j ∈ S.erase i, (a i + a j) / (k - 1 : ℝ) := by
      exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1.symm
    rw [eq, ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
  unfold edges
  rw [sum_congr rfl one, ← sum_div, sum_add_distrib, ← mul_sum, delete_mass]
  ring

theorem feasible (a : V → ℝ) (pos : ∀ i, 0 ≤ a i) {k : ℕ} (hk : 2 ≤ k)
    (S : Finset V) (size : S.card ≤ k) :
    edges (spread a k) S ≤ 2 * ∑ i ∈ S, a i := by
  have two : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have le : (S.card : ℝ) ≤ k := by exact_mod_cast size
  rw [attain, div_le_iff₀ (by linarith)]
  have h := mul_le_mul_of_nonneg_right le (sum_nonneg (s := S) fun i _ => pos i)
  linarith

omit [DecidableEq V] in
lemma pair_mean (a : V → ℝ) (S : Finset V) (two : 2 ≤ S.card) (p : ℝ)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i + a j ≤ 2 * p) :
    ∑ i ∈ S, a i ≤ S.card * p := by
  classical
  have row (i : V) (hi : i ∈ S) :
      (S.card - 1 : ℝ) * a i + ∑ j ∈ S.erase i, a j ≤ (S.card - 1 : ℝ) * (2 * p) := by
    have h : ∑ j ∈ S.erase i, (a i + a j) ≤ ∑ _j ∈ S.erase i, 2 * p :=
      sum_le_sum fun j hj => pair i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  have h := sum_le_sum row
  rw [sum_add_distrib, ← mul_sum, delete_mass, sum_const, nsmul_eq_mul] at h
  have two' : (2 : ℝ) ≤ S.card := by exact_mod_cast two
  apply le_of_mul_le_mul_left _ (show 0 < (S.card - 1 : ℝ) by linarith)
  linarith

omit [DecidableEq V] in
/-- A uniform cap on all induced densities follows from just the worst pair
and one test of the total budget. Double counting removes the other sizes. -/
theorem upper (x : V → V → ℝ) (diag : ∀ i, x i i = 0)
    (a : V → ℝ) (pos : ∀ i, 0 ≤ a i) {k : ℕ} (hk : 2 ≤ k)
    (U : Finset V) (ok : ∀ T ⊆ U, T.card ≤ k → edges x T ≤ 2 * ∑ j ∈ T, a j)
    (p : ℝ) (pair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → a i + a j ≤ 2 * p)
    (total : (U.card - 1 : ℝ) * (∑ i ∈ U, a i) ≤ U.card * (k - 1 : ℝ) * p)
    (S : Finset V) (sub : S ⊆ U) (two : 2 ≤ S.card) :
    edges x S ≤ 2 * S.card * p := by
  by_cases small : S.card ≤ k
  · have h := pair_mean a S two p (fun i hi j hj => pair i (sub hi) j (sub hj))
    linarith [ok S sub small]
  have ks : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ss : (2 : ℝ) ≤ S.card := by exact_mod_cast two
  have us : (S.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card sub
  have h := average x diag a hk S (by omega) (fun T st e => ok T (st.trans sub) e.le)
  have mono : ∑ j ∈ S, a j ≤ ∑ j ∈ U, a j :=
    sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => pos j)
  have hv : 0 ≤ ∑ j ∈ U, a j := sum_nonneg fun j _ => pos j
  have u := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ U.card by positivity)
  have v := mul_le_mul_of_nonneg_left mono (show 0 ≤ (U.card : ℝ) * (S.card - 1 : ℝ) by
    exact mul_nonneg (by positivity) (by linarith))
  have r := mul_le_mul_of_nonneg_right us hv
  have t := mul_le_mul_of_nonneg_left total (show (0 : ℝ) ≤ S.card by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (U.card : ℝ) * (k - 1 : ℝ) by
    exact mul_pos (by linarith) (by linarith))
  linarith

end CHSH.Quantum.Shared.Density
