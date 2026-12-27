module

public import LeanSmallProblems.TopKVoting.SparseStairs

/-! # No uniform denominator for the full order tests, even on two ballots -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseDenominator
open SparseStairs SparseHeights SparseBlock SparseBatch SparseOffers SparseCoalitions SparseFine

variable {k : ℕ} {c κ h : ℝ}

lemma cap (k : ℕ) (hc : 0 ≤ c) (h : ℝ) :
    capacity (B k hc) (w c) h (g k c) = fun _ => h - 2*c := by
  ext
  change h + (∑ a, g k c a) - ∑ i, w c i = h - 2*c
  rw [mass,SparseStairs.demand]
  ring

theorem criterion (k : ℕ) (hc : 0 ≤ c) (h : ℝ) (hh : 0 ≤ h - 2 * c) :
    Common (B k hc) true (fine (B k hc)) (w c) h (g k c) ↔
      c*k ≤ ((k:ℝ)+1) * (h-2*c) := by
  constructor
  · rintro ⟨_,hf⟩
    have h0 := hf {(0:Name k)} ⟨_,rfl⟩
    rw [cap] at h0
    have h0 := (flow (B k hc) true (0 : Name k) (w c) (g k c) _ (B k hc).w0 hh).mp h0
    have he := h0 _ _ _ (realizes k hc)
    change dot (g k c) _ ≤ dot (w c) _ + _ at he
    rw [SparseStairs.score,SparseStairs.cost,end_price] at he
    simp only [pay,↓reduceIte,Bool.false_eq_true,Nat.cast_add,Nat.cast_zero,Nat.cast_one] at he
    linarith only [he]
  intro hlim
  refine ⟨?_,?_⟩
  · intro a
    unfold g; split <;> [exact hc; exact le_rfl]
  rintro _ ⟨s,rfl⟩
  rw [cap]
  refine (flow (B k hc) true s (w c) (g k c) _ (B k hc).w0 hh).mpr ?_
  intro d X I hr
  have h1 : X (last k) ≤ ((k:ℝ)+1)*I false + k*I true := step hr k le_rfl
  have h2 := mul_le_mul_of_nonneg_left (final hr true) (Nat.cast_nonneg (α := ℝ) k)
  have h3 : ((k:ℝ)+1) * (X (last k) - I false - 2*I true) ≤ k*d := by
    linarith only [h1,h2,hr.i0 true]
  change dot (g k c) _ ≤ dot (w c) _ + _
  rw [SparseStairs.score,SparseStairs.cost]
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h3 hc, mul_le_mul_of_nonneg_right hlim hr.d0]

def Small (k : ℕ) (hc : 0 ≤ c) (h : ℝ) :=
  ∀ (s : Name k) (d : ℕ), d ≤ k → ∀ (X : Name k → ℕ) (I : Bool → ℕ),
    Row (B k hc) true s d (fun a => X a) (fun i => I i) →
      dot (g k c) (fun a => X a) ≤ dot (w c) (fun i => I i) + (h-2*c)*d

lemma bounded (hk : 0 < k) (hc : 0 ≤ c) (hh : 0 ≤ h - 2 * c)
    (he : c * ((k : ℝ) - 1) ≤ k * (h - 2 * c)) : Small k hc h := by
  intro s d hd X I hr
  rw [SparseStairs.score,SparseStairs.cost]
  by_cases hz : I false + I true = 0
  · have h1 := step hr k le_rfl
    have hi : I false = 0 := by omega
    have hj : I true = 0 := by omega
    have ht : (X (last k) : ℝ) ≤ 0 := by simpa [last,hi,hj] using h1
    have hp := mul_nonneg hh (Nat.cast_nonneg (α := ℝ) d)
    simp only [hi,hj,Nat.cast_zero,mul_zero,zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos hc ht).trans hp
  have h1 : (1:ℝ) ≤ (I false:ℝ) + I true := by
    exact_mod_cast (show 1 ≤ I false + I true by omega)
  have h2 := final hr true
  have ha : (X (last k):ℝ) - I false - 2*I true ≤ (d:ℝ) - 1 := by
    linarith only [h1,h2]
  have h3 : (d:ℝ) ≤ k := by exact_mod_cast hd
  have h4 : (k:ℝ) * ((X (last k):ℝ) - I false - 2*I true) ≤ ((k:ℝ)-1)*d := by
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k),h3]
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by exact_mod_cast hk)
  linarith only [mul_le_mul_of_nonneg_left h4 hc,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d)]

/-- The prescribed column vector passes all tests of integral price at most k,
for every zero simultaneously. It fails for the actual unit support price h=1. -/
theorem unbounded (k : ℕ) (hk : 0 < k) :
    ∃ (c : ℝ) (hc : 0 ≤ c), 0 < c ∧ 0 ≤ 1 - 2*c ∧ Small k hc 1 ∧
      ¬ Common (B k hc) true (fine (B k hc)) (w c) 1 (g k c) := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < 3*(k:ℝ)-1 := by linarith
  let c : ℝ := k/(3*(k:ℝ)-1)
  have hc : 0 < c := div_pos (by linarith) h0
  have he : c*(3*(k:ℝ)-1) = k := div_mul_cancel₀ _ h0.ne'
  have hh : 0 ≤ 1 - 2*c := by
    apply nonneg_of_mul_nonneg_left _ h0
    linarith only [he,hp]
  refine ⟨c,hc.le,hc,hh,bounded hk hc.le hh (by linarith only [he]),?_⟩
  rw [criterion _ _ _ hh]
  have hz : 1 < 3*c := by
    apply lt_of_mul_lt_mul_right _ h0.le
    linarith only [he]
  linarith only [he,hz]

end TopKVoting.SparseDenominator
