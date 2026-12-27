module

public import LeanSmallProblems.TopKVoting.SparseFailure

/-! # An asymptotically full common retention of ballot weights

The same logarithmic account that proves a strict improvement over
three pays for the discarded weights. It is used only once per ballot,
regardless of the number of names it reports.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.SparseRetention
open Paper Biased Ballots Mixed TwoOmissions RandomUpper LogBudget SparseFailure
open Cycles (avg_mul avg_add avg_sub avg_const)

variable {k n : ℕ} [NeZero n] {σ : Profile k n} {u : ℝ}

def loss (u : ℝ) := u + 2 / (1 - log u)

lemma tangent_bound {s v t : ℝ} (hs : 0 < s) (hsv : s ≤ v) (hv : v ≤ 1) (ht : 0 < t) :
    (1 - log t) * v ≤ log v - log s + 1 / t * s := by
  have hv' := hs.trans_le hsv
  have he := tangent ht (div_pos hs hv')
  rw [log_div hs.ne' hv'.ne',sub_div,div_self ht.ne'] at he
  have ha := mul_le_mul_of_nonneg_right he hv'.le
  rw [sub_mul (s/v/t),div_right_comm,div_mul_cancel₀ _ hv'.ne'] at ha
  have hb := mul_le_of_le_one_right (sub_nonneg.mpr (log_le_log hs hsv)) hv
  linarith only [ha,hb,show (1:ℝ)/t*s = s/t by ring]

variable (P : Model σ u)

lemma initial : share σ P.start ≤ u := by
  have he (i) : P.start i ≤ u + (1-u)/P.M * (P.B i-P.M) := by
    rw [Model.start,Model.g]
    have hM := P.mpos
    have hB := one_pos.trans_le (P.b1 i)
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr P.hu'.le) (sq_nonneg (P.B i-P.M))]
  have ht := mono σ he
  rwa [avg_add,avg_const,avg_mul,avg_sub,avg_const,show share σ P.B = P.M from rfl,
    sub_self,mul_zero,add_zero] at ht

lemma spent (hl : 1 ≤ -log u) :
    share σ (fun i => log (P.stop i) - log (P.start i)) ≤ 1 + u * (-log u) := by
  let r i a := (P.X a-P.Z i a)/(P.X a-P.g)
  let w := price P.p P.d u
  have hr (a) : share σ (fun i => r i a) ≤ 1 := by
    have he : share σ (fun i => r i a) = share σ (fun i => P.X a-P.Z i a)/(P.X a-P.g) := by
      unfold r share
      rw [← sum_div,div_right_comm]
    rw [he,avg_sub,avg_const,div_le_iff₀ (by linarith [P.x1 a,P.g1] : 0 < P.X a-P.g),one_mul]
    exact sub_le_sub_left (P.wins a).le _
  have hs (i) : log (P.stop i) - log (P.start i) ≤ ∑ a, w a * r i a :=
    (ledger (σ.report i) P.d P.X (P.Z i) P.p u (P.B i) P.g P.hu hl
      (P.b1 i) P.g0 P.g1 P.reserve P.p0 P.x1 P.xd (P.zx i) (P.gap i) (P.prior_bound i)).1
  refine (mono σ hs).trans ?_
  have he : share σ (fun i => ∑ a, w a * r i a) =
      ∑ a, w a * share σ (fun i => r i a) := by
    unfold share
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun a _ => by rw [← mul_sum,mul_div_assoc]
  rw [he]
  have hw : ∑ a, w a = 1 + u * (-log u) := by simp [w,price,sum_add_distrib,P.p1]
  rw [← hw]
  exact sum_le_sum fun a _ => mul_le_of_le_one_right (price_nonneg P.p0 P.hu hl P.d a) (hr a)

/-- An explicit finite loss, tending to zero independently of the number of voters. -/
theorem kept (hl : 1 ≤ -log u) : 1 - loss u ≤ share σ P.keep := by
  have ht := mono σ fun i => tangent_bound (P.start0 i) (P.rises i) (P.stop1 i) P.hu
  rw [avg_mul,avg_add,avg_mul] at ht
  have hu : 0 < 1-log u := by linarith
  have hi := mul_le_mul_of_nonneg_left (initial P) (show 0 ≤ 1/u from one_div_nonneg.mpr P.hu.le)
  rw [one_div_mul_cancel P.hu.ne'] at hi
  have hs : share σ P.stop ≤ loss u := by
    rw [← mul_le_mul_iff_right₀ hu,loss,mul_add,mul_div_cancel₀ _ hu.ne']
    linarith only [ht,spent P hl,hi,P.hu]
  unfold Model.keep
  rw [avg_sub,avg_const]
  exact sub_le_sub_left hs _

end TopKVoting.SparseRetention
