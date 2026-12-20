module
public import LeanSmallProblems.CHSH.SharedTag

/-! # Recovering a compressed record, and pooling costs

Algebraic bounds for the second random code, balanced binary splits,
and the square-summed joint distance at distinct sites.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Tree
open Reverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma proj_no {P : Op H} (h : Projection P) : Projection (LinearMap.id - P) := by
  constructor
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right, h.sym]
  · intro x
    simp [h.idem]

lemma proj_id : Projection (LinearMap.id : Op H) := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- For the correct branch, the true label must pass and other labels
with the same code must fail. Labels outside the bin are skipped. -/
def correct (P : Op H) (truth hit : Prop) [Decidable truth] [Decidable hit] : Op H :=
  if truth then P else if hit then LinearMap.id - P else LinearMap.id

lemma correct_proj {P : Op H} (h : Projection P)
    (truth hit : Prop) [Decidable truth] [Decidable hit] :
    Projection (correct P truth hit) := by
  unfold correct
  split
  · exact h
  split
  · exact proj_no h
  · exact proj_id

section Recovery
variable {I S : Type*} [Fintype S] (p : S → ℝ) (P : I → Op H)
    (truth : I → Prop) (hit : S → I → Prop)
    [DecidablePred truth] [∀ s, DecidablePred (hit s)]

def path (s : S) (i : I) : Op H := correct (P i) (truth i) (hit s i)

def charge (v : H) (b : ℝ) (i : I) :=
  if truth i then ‖v - P i v‖ ^ 2 else b * ‖P i v‖ ^ 2

lemma single (v : H) {b : ℝ} (hp : ∑ s, p s = 1) (i : I)
    (coll : ¬truth i → ∑ s, (if hit s i then p s else 0) ≤ b) :
    ∑ s, p s * ‖v - path P truth hit s i v‖ ^ 2 ≤ charge P truth v b i := by
  by_cases t : truth i
  · simp only [charge, path, correct, ite_eq_left t, ← sum_mul, hp, one_mul, le_refl]
  · have e (s : S) : p s * ‖v - path P truth hit s i v‖ ^ 2 =
        (if hit s i then p s else 0) * ‖P i v‖ ^ 2 := by
      by_cases a : hit s i <;> simp [path, correct, t, a]
    simp only [e, charge, ite_eq_right t, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (coll t) (sq_nonneg _)

/-- The expected deficit of the coherent correct path. The order is
arbitrary and collisions of different tests need not be independent. -/
theorem decode (v : H) {b : ℝ} (hp : ∑ s, p s = 1) (pos : ∀ s, 0 ≤ p s)
    (pr : ∀ i, Projection (P i))
    (coll : ∀ i, ¬truth i → ∑ s, (if hit s i then p s else 0) ≤ b)
    (l : List I) :
    ∑ s, p s * (2 * ⟪v,v⟫ - 2 * ⟪cascade (path P truth hit s) l v,v⟫) ≤
      4 * (l.map (charge P truth v b)).sum := by
  have g (s : S) := Reverse.overlap (T := path P truth hit s)
    (fun i => correct_proj (pr i) (truth i) (hit s i)) v l
  refine (sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left (g s) (pos s)).trans ?_
  simp_rw [mul_left_comm (p _) 4, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  clear g
  induction l with
  | nil => simp [loss]
  | cons i l ih =>
    simp only [loss, List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    exact add_le_add (single p P truth hit v hp i (coll i)) ih

end Recovery

/-- A tree of subsets of a finite coordinate type. The depth bound
permits leaves at different levels. -/
inductive Split {I : Type*} [DecidableEq I] : ℕ → Finset I → Prop
  | leaf (d : ℕ) (i : I) : Split d {i}
  | node {d : ℕ} {s t : Finset I} (dis : Disjoint s t)
      (a : Split d s) (b : Split d t) : Split (d+1) (s ∪ t)

/-- Given the two-child entropy inequality, each coordinate pays its
own pinching charge at most once per tree level. -/
theorem aggregate {I : Type*} [DecidableEq I] (cost : Finset I → ℝ) (leaf fee : I → ℝ)
    (nonneg : ∀ i, 0 ≤ fee i)
    (base : ∀ i, cost {i} ≤ leaf i)
    (step : ∀ s t, Disjoint s t →
      cost (s ∪ t) ≤ cost s + cost t + ∑ i ∈ s ∪ t, fee i)
    {s : Finset I} {d : ℕ} (h : Split d s) :
    cost s ≤ (∑ i ∈ s, leaf i) + d * ∑ i ∈ s, fee i := by
  induction h with
  | leaf d i =>
    simp only [sum_singleton]
    exact (base i).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (nonneg i)))
  | @node d s t dis _ _ ih jh =>
    have r := step s t dis
    rw [sum_union dis] at r
    rw [sum_union dis, sum_union dis, Nat.cast_succ]
    linarith

section Thinning
variable {I S : Type*} [Fintype I] [Fintype S]

/-- Apply the chain rule to a random subset. The pointwise inequality
is the conditional entropy comparison supplied by strong subadditivity. -/
theorem thin (p : S → ℝ) (keep : S → I → ℝ) (term : I → ℝ)
    (cost : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (fair : ∀ i, ∑ s, p s * keep s i = 1 / 2)
    (chain : ∀ s, ∑ i, keep s i * term i ≤ cost s) :
    ∑ i, term i ≤ 2 * ∑ s, p s * cost s := by
  have h := sum_le_sum (s := univ) fun s _ =>
    mul_le_mul_of_nonneg_left (chain s) (hp s)
  simp only [mul_sum, ← mul_assoc] at h
  rw [sum_comm] at h
  simp_rw [← sum_mul, fair, ← mul_sum] at h
  linarith

/-- The entropy loss is bounded by the difference between two
dephasing costs. A fair coin on a match contributes to both costs. -/
theorem coin (before after fine mean p fee : ℝ)
    (identity : before - after = fine - mean)
    (upper : fine ≤ fee) (lower : (1 - p) * fee ≤ mean) :
    before - after ≤ p * fee := by
  linarith
end Thinning

end CHSH.Quantum.Shared.Tree

namespace CHSH.Quantum.Shared.Batch.Test
open Reverse
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B]

/-- Unlike the full-report comparison, the new cost need not be bounded
by twice the original one. Keep both errors in the estimate. -/
theorem two_costs (T : Test H B) {W : Op H} (hc : T.Compatible W) (hw : ∀ z, ‖W z‖ ≤ ‖z‖)
    (v : H) :
    ⟪v, W v⟫ - ⟪v, T.K (W v)⟫ ≤ 2 * (T.err v + T.errR v) := by
  have h := sum_le_sum (s := univ) fun i _ => site_term (T.p i) (T.m i) (T.r i)
    (T.pm i) (T.mr i) (hc i).1 (hc i).2.1 (hc i).2.2 hw v
  have ep (i : B) : ⟪T.P i v, W (T.P i v)⟫ = ⟪v, T.P i (W v)⟫ := by
    rw [(hc i).1 v, (T.p i).sym, (T.p i).idem]
  have eR (i : B) : ⟪T.R i v, W (T.R i v)⟫ = ⟪v, T.R i (W v)⟫ := by
    rw [(hc i).2.2 v, (T.r i).sym, (T.r i).idem]
  simp only [ep, eR, sum_sub_distrib, ← sum_div, sum_add_distrib,
    ← inner_sum, T.sumP, T.sumR] at h
  rw [ip_K]
  simp_rw [fun i => (hc i).2.2 v] at h
  unfold errR err
  linarith

theorem pool {l : List (Test H B)} (h : Across l) (v : H) :
    ⟪v, v⟫ - ⟪v, product l v⟫ ≤ 2 * (l.map fun S => S.err v + S.errR v).sum := by
  induction l with
  | nil => simp [product]
  | cons S l ih =>
    obtain ⟨hs, hl⟩ := List.pairwise_cons.mp h
    have t := S.two_costs (S.product_commute l hs) (product_contract l) v
    have u := ih hl
    rw [product, LinearMap.comp_apply, List.map_cons, List.sum_cons]
    linarith

theorem pooled_tv {l : List (Test H B)} (h : Across l) (v : H)
    {Z : Type*} [Fintype Z] (x y : Z → H)
    (hx : ∑ z, ‖x z‖ ^ 2 = 1) (hy : ∑ z, ‖y z‖ ^ 2 = 1)
    (refine_dist : ∑ z, ‖x z - y z‖ ^ 2 ≤ 2 * (⟪v, v⟫ - paired l v v)) :
    ((∑ z, |‖x z‖ ^ 2 - ‖y z‖ ^ 2|) / 2) ^ 2 ≤ 4 * (l.map fun S => S.err v + S.errR v).sum := by
  rw [pairing h] at refine_dist
  linarith [Reverse.tv_bound x y hx hy, pool h v]

end CHSH.Quantum.Shared.Batch.Test
