module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # Two different prices for the two children
See notes/rotation-tree.md for the continuous radial arguments.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeWeight
open Real Finset Filter Topology

def price (b : Bool) : ℝ := if b then (2 ^ 80 : ℝ)⁻¹ else (2 ^ 576 : ℝ)⁻¹
def weight (b : Bool) : ℝ := if b then 4 / 5 else 1 / 5

theorem priceBound (b : Bool) : weight b ^ 256 ≤ price b := by
  cases b
  · change ((1 : ℝ) / 5) ^ 256 ≤ (2 ^ 576 : ℝ)⁻¹
    rw [show 576 = 9 * 64 by norm_num, pow_mul, ← inv_pow,
        show 256 = 4 * 64 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · norm_num [price, weight]

theorem total (n : ℕ) :
    ∑ w : Fin n → Bool, ∏ i, weight (w i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => weight b)]
  have e : ∑ b, weight b = 1 := by rw [Fintype.sum_bool]; norm_num [weight]
  simp only [e, prod_const_one]

theorem oneWord {n : ℕ} (w : Fin n → Bool) {p g : ℝ} (hp : 0 < p)
    (up : p ≤ 1 / 256) (h : ∏ i, price (w i) ≤ g) :
    ∏ i, weight (w i) ≤ g ^ p := by
  have pw (b : Bool) : 0 < weight b := by cases b <;> norm_num [weight]
  have uw (b : Bool) : weight b ≤ 1 := by cases b <;> norm_num [weight]
  have pos : 0 < ∏ i, weight (w i) := prod_pos fun _ _ => pw _
  have small : ∏ i, weight (w i) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin n, (1 : ℝ) := prod_le_prod₀ (fun _ _ => (pw _).le) (fun _ _ => uw _)
      _ = 1 := by simp
  have bd : (∏ i, weight (w i)) ^ 256 ≤ g := by
    rw [← prod_pow]
    exact (prod_le_prod₀ (fun _ _ => pow_nonneg (pw _).le _)
      (fun _ _ => priceBound _)).trans h
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) bd hp.le)
  rw [← Real.rpow_natCast_mul pos.le]
  conv_lhs => rw [← Real.rpow_one (∏ i, weight (w i))]
  exact Real.rpow_le_rpow_of_exponent_ge pos small (by norm_num; linarith)

/-- One block beyond each threshold is enough. -/
theorem divergent {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {p : ℝ}
    (hp : 0 < p) (up : p ≤ 1 / 256)
    (trees : ∀ t : ℕ, ∃ n : ℕ, ∃ f : (Fin n → Bool) → ℕ,
      Function.Injective f ∧ (∀ w, t ≤ f w) ∧
        ∀ w, ∏ i, price (w i) ≤ g (f w)) : ¬ Summable (fun i => g i ^ p) := by
  classical
  intro sm
  let L := ∑' i, g i ^ p
  have near : L - 1 < L := by linarith
  obtain ⟨t, ht⟩ := (sm.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds near)).exists
  obtain ⟨n, f, inj, after, pay⟩ := trees t
  let s := univ.image f
  have ds : Disjoint (range t) s := by
    refine disjoint_left.mpr fun i hi hs => ?_
    obtain ⟨w, _, rfl⟩ := mem_image.mp hs
    exact (mem_range.mp hi).not_ge (after w)
  have lo : 1 ≤ ∑ i ∈ s, g i ^ p := by
    unfold s
    rw [sum_image inj.injOn, ← total n]
    exact sum_le_sum fun w _ => oneWord w hp up (pay w)
  have hi := sm.sum_le_tsum (range t ∪ s) (fun i _ => Real.rpow_nonneg (hg i) p)
  rw [sum_union ds] at hi
  change L - 1 < ∑ i ∈ range t, g i ^ p at ht
  change (∑ i ∈ range t, g i ^ p) + (∑ i ∈ s, g i ^ p) ≤ L at hi
  linarith

end RotationFloorTreeWeight
