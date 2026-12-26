module

public import LeanSmallProblems.TopKVoting.AxisForest
public import LeanSmallProblems.TopKVoting.SparseRate

/-! # Weight and numerical estimates for the sparse forest argument -/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.ForestEstimate
open AxisForest

variable {A J Z : Type*} [DecidableEq A]

/-- All branching incidences can be paid for by names visited at most
at endpoints. No lower bound on the mass of an individual path is used. -/
theorem branch_mass {loc : J → A → Z} {neigh : J → Finset A}
    (hinj : Function.Injective loc) (hs : Compatible loc neigh)
    (S : Finset J) (hmin : ∀ j ∈ S, 2 ≤ #(neigh j))
    (ea : A → ℝ) (ej : J → ℝ) {v H : ℝ} (hv : 0 < v)
    (ha : ∀ a ∈ S.biUnion neigh, ea a ≤
      if 3 ≤ degree S neigh a then 2 * (0.95 * v) else 0)
    (hj : ∀ j ∈ S, ej j ≤
      if 3 ≤ #(neigh j) then (#(neigh j) : ℝ) * (0.95 * v) / 2 else 0)
    (hl : 0.37 * v * #{a ∈ S.biUnion neigh | degree S neigh a = 1} ≤ 2+3*H) :
    (∑ a ∈ S.biUnion neigh, ea a) + (∑ j ∈ S, ej j) ≤ (190/37)*(2+3*H) := by
  have hc := branching hinj hs S hmin
  let D := S.biUnion neigh
  have h1 (a : A) (had : a ∈ D) : ea a ≤ 2*(0.95*v)*excess (degree S neigh a) := by
    apply (ha a had).trans
    split
    next h =>
      have ht : (1:ℝ) ≤ excess (degree S neigh a) := by
        exact_mod_cast (show 1 ≤ excess (degree S neigh a) by unfold excess; omega)
      exact le_mul_of_one_le_right (by positivity) ht
    positivity
  have h2 (j : J) (hjs : j ∈ S) : ej j ≤ 2*(0.95*v)*excess #(neigh j) := by
    apply (hj j hjs).trans
    split
    next h =>
      have ht : (#(neigh j):ℝ) ≤ 4 * (excess #(neigh j):ℝ) := by
        exact_mod_cast (show #(neigh j) ≤ 4 * excess #(neigh j) by unfold excess; omega)
      linarith [mul_le_mul_of_nonneg_right ht hv.le]
    positivity
  apply (add_le_add (sum_le_sum h1) (sum_le_sum h2)).trans
  rw [← mul_sum,← mul_sum,← mul_add,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_add]
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity : 0 ≤ (2:ℝ)*(0.95*v))).trans
  linarith only [hl]

/-- Tail costs for the initial and final heights. -/
def phi (x : ℝ) := x - 1 - log x

lemma phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phi x :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hx)

lemma phi_large {x : ℝ} (hx : 20 / 19 ≤ x) : 1 / 800 ≤ phi x := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x / (20/19) by positivity)
  rw [log_div hp.ne' (by norm_num),div_div_eq_mul_div] at h
  have hb : log (20/19) < (20/19-1-1/800:ℝ) := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 3)
    norm_num [sum_range_succ,Nat.factorial]
  unfold phi
  linarith

lemma tiny {α : ℝ} (ha : 0 < α) (hd : 1 + log α ≤ 1 / 600000) : α < 0.368 := by
  have h : α ≤ exp (1/600000) / exp 1 := by
    rw [le_div_iff₀ (exp_pos _),← log_le_iff_le_exp (by positivity),log_mul ha.ne'
      (exp_pos 1).ne',log_exp]
    linarith
  apply h.trans_lt
  rw [div_lt_iff₀ (exp_pos _)]
  have hu := exp_bound' (x := 1/600000) (by norm_num) (by norm_num) (n := 1) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial] at hu
  linarith [exp_one_gt_d9]

lemma small_miss : exp (-(112*0.05)) ≤ 1/260 ∧ exp (-(112*0.016)) ≤ 0.17 := by
  have h : exp (112*0.05) ≥ 260 := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 11)
    norm_num [sum_range_succ,Nat.factorial]
  have h' : exp (112*0.016) ≥ 100/17 := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [sum_range_succ,Nat.factorial]
  rw [exp_neg,exp_neg,inv_eq_one_div,inv_eq_one_div]
  constructor <;> rw [div_le_iff₀ (exp_pos _)] <;> linarith

/-- The deterministic and expectation bounds cannot hold at once at a
defect of 1/600000. All decimal inputs here are exact rationals. -/
theorem numerical {Δ H Z T P J : ℝ}
    (hd : Δ ≤ 1 / 600000) (hh : H ≤ 11500 * Δ) (hz : Z ≤ 103 * Δ) (ht : T ≤ 12310 * Δ)
    (hp : P ≤ 800 * Δ + 2 * exp (-(112 * 0.05)) + T + Z / 0.016)
    (hj : J ≤ (0.95 - 0.39) * (exp (-(112 * 0.016)) + 800 * Δ) + 0.016 * T)
    (hw : 0.428 ≤
      0.016 * ((190 / 37) * (2 + 3 * H) + H) + Z + J + 2.85 * H + 2.328 * P) :
    False := by
  obtain ⟨h1,h2⟩ := small_miss
  norm_num at *
  linarith

end TopKVoting.ForestEstimate
