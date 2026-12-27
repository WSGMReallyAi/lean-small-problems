module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # Stopping each block at an independently prescribed positive target
See notes/rotation-tree.md for the physical construction of the blocks.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeTarget
open Finset

/-- Use only a finite block. No sign assumption on the steps is needed. -/
theorem stopWithin {f : ℕ → ℝ} {b δ : ℝ} {N : ℕ} (pb : 0 < b)
    (reach : b ≤ ∑ i ∈ range N, f i) (step : ∀ i < N, f i ≤ δ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ b ≤ ∑ i ∈ range k, f i ∧
      (∑ i ∈ range k, f i) < b + δ ∧ ∀ j < k, (∑ i ∈ range j, f i) < b := by
  classical
  have ex : ∃ k : ℕ, b ≤ ∑ i ∈ range k, f i := ⟨N, reach⟩
  let k := Nat.find ex
  have hit : b ≤ ∑ i ∈ range k, f i := Nat.find_spec ex
  have early : ∀ j < k, (∑ i ∈ range j, f i) < b := fun _ hj =>
    lt_of_not_ge (Nat.find_min ex hj)
  have pos : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, range_zero, sum_empty] at hit
    exact pb.not_ge hit
  have bound : k ≤ N := Nat.find_min' ex reach
  refine ⟨k, pos, bound, hit, ?_, early⟩
  have prev : k - 1 < k := by omega
  calc
    _ = ∑ i ∈ range (k - 1 + 1), f i := by rw [Nat.sub_add_cancel pos]
    _ = (∑ i ∈ range (k - 1), f i) + f (k - 1) := sum_range_succ _ _
    _ < b + δ := add_lt_add_of_lt_of_le (early _ prev) (step _ (prev.trans_le bound))

theorem stop {f : ℕ → ℝ} {b δ : ℝ} (pb : 0 < b)
    (reach : ∃ n : ℕ, b ≤ ∑ i ∈ range n, f i) (step : ∀ i, f i ≤ δ) :
    ∃ k : ℕ, 0 < k ∧ b ≤ ∑ i ∈ range k, f i ∧
      (∑ i ∈ range k, f i) < b + δ ∧ ∀ j < k, (∑ i ∈ range j, f i) < b := by
  obtain ⟨n, hn⟩ := reach
  obtain ⟨k, pos, _, hit, up, prev⟩ := stopWithin pb hn (fun i _ => step i)
  exact ⟨k, pos, hit, up, prev⟩

theorem blockIff {b δ A : ℕ → ℝ} (pb : ∀ s, 0 ≤ b s) (err : Summable δ)
    (lo : ∀ s, b s ≤ A s) (hi : ∀ s, A s ≤ b s + δ s) :
    Summable A ↔ Summable b :=
  ⟨fun h => h.of_nonneg_of_le pb lo,
    fun h => (h.add err).of_nonneg_of_le (fun s => (pb s).trans (lo s)) hi⟩

/-- All choices are made for a single family of blocks. The positive target
sequence itself may be nonsummable. -/
theorem targets {f : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {b δ : ℕ → ℝ}
    (pb : ∀ s, 0 < b s) (err : Summable δ)
    (reach : ∀ s, b s ≤ ∑ i ∈ range (N s), f s i)
    (step : ∀ s i, i < N s → f s i ≤ δ s) :
    ∃ k : ℕ → ℕ, (∀ s, 0 < k s ∧ k s ≤ N s ∧ b s ≤ ∑ i ∈ range (k s), f s i ∧
      (∑ i ∈ range (k s), f s i) < b s + δ s ∧
        ∀ j < k s, (∑ i ∈ range j, f s i) < b s) ∧
      (Summable (fun s => ∑ i ∈ range (k s), f s i) ↔ Summable b) := by
  choose k hk using fun s => stopWithin (pb s) (reach s) (step s)
  exact ⟨k, hk, blockIff (fun s => (pb s).le) err (fun s => (hk s).2.2.1)
    (fun s => (hk s).2.2.2.1.le)⟩

/-- The next block can depend on the whole prefix.  A state X can carry
the full prefix as well as its transfer function.  No compatibility
between independently chosen finite witnesses is assumed. -/
theorem successive {X : Type*} (x₀ : X) {b δ : ℕ → ℝ}
    (block : ℕ → X → ℕ → ℕ → ℝ) (len : ℕ → X → ℕ → ℕ)
    (extend : ℕ → X → ℕ → ℕ → X)
    (pb : ∀ s, 0 < b s) (err : Summable δ)
    (reach : ∀ s x, ∃ d, b s ≤ ∑ i ∈ range (len s x d), block s x d i)
    (step : ∀ s x d i, i < len s x d → block s x d i ≤ δ s) :
    ∃ (x : ℕ → X) (d k : ℕ → ℕ), x 0 = x₀ ∧
      (∀ s, x (s + 1) = extend s (x s) (d s) (k s) ∧
        0 < k s ∧ k s ≤ len s (x s) (d s) ∧
        b s ≤ ∑ i ∈ range (k s), block s (x s) (d s) i ∧
        (∑ i ∈ range (k s), block s (x s) (d s) i) < b s + δ s) ∧
      (Summable (fun s => ∑ i ∈ range (k s), block s (x s) (d s) i) ↔ Summable b) := by
  choose D hD using reach
  choose K hK using fun s x => stopWithin (pb s) (hD s x) (step s x (D s x))
  let x : ℕ → X := Nat.rec x₀ (fun s y => extend s y (D s y) (K s y))
  refine ⟨x, fun s => D s (x s), fun s => K s (x s), rfl, ?_, ?_⟩
  · intro s
    obtain ⟨pos, maxK, bd, top, _⟩ := hK s (x s)
    exact ⟨rfl, pos, maxK, bd, top⟩
  · exact blockIff (fun s => (pb s).le) err (fun s => (hK s (x s)).2.2.1)
      (fun s => (hK s (x s)).2.2.2.1.le)

/-- The moment comparison within one finite block. -/
theorem changePower {f : ℕ → ℝ} {n : ℕ} {x p q : ℝ} (pq : p ≤ q)
    (pos : ∀ i < n, 0 < f i) (hi : ∀ i < n, f i ≤ x) :
    ∑ i ∈ range n, f i ^ q ≤ x ^ (q - p) * ∑ i ∈ range n, f i ^ p := by
  rw [mul_sum]
  refine sum_le_sum fun i hi' => ?_
  have h := pos i (mem_range.mp hi')
  calc
    _ = f i ^ (q - p) * f i ^ p := by rw [← Real.rpow_add h, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le
      (hi i (mem_range.mp hi')) (sub_nonneg.mpr pq)) (Real.rpow_nonneg h.le _)

end RotationFloorTreeTarget
