module
public import LeanSmallProblems.CHSH.SharedReverse

/-! # Full-list predictions and a product of overlaps

The first step takes the symmetric positive form supplied by the standard
form of the spectator algebra as a hypothesis. The remaining steps are
real Hilbert space inequalities for dilated measurements.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Batch
open Spin Reverse
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B]

/-- Apply positivity to the difference of the actual measurement and the
reflected report. The two diagonal sums are self-overlaps. -/
theorem reflect {a b : ℝ} {xx xf ff : B → ℝ}
    (pos : ∀ i, 0 ≤ xx i - 2 * xf i + ff i)
    (bound : ∑ i, xx i ≤ 1) (actual : 1 - ∑ i, xf i ≤ a)
    (copy : b = 1 - ∑ i, ff i) : b ≤ 2 * a := by
  have e := sum_nonneg (s := univ) fun i _ => pos i
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at e
  linarith

lemma young (x y : H) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have e : 0 ≤ ⟪x - y, x - y⟫ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at e
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  linarith [real_inner_comm x y]

/-- P and R need not commute. The third measurement M commutes with both. -/
lemma site_term {P M R W : Op H} (p : Projection P) (m : Projection M)
    (r : Projection R) (pm : Function.Commute P M) (mr : Function.Commute M R)
    (wp : Function.Commute W P) (wm : Function.Commute W M)
    (wr : Function.Commute W R) (hw : ∀ z, ‖W z‖ ≤ ‖z‖) (v : H) :
    (⟪P v, W (P v)⟫ + ⟪R v, W (R v)⟫) / 2 - ⟪P v, W (R v)⟫ ≤
      ‖P v - M v‖ ^ 2 + ‖M v - R v‖ ^ 2 := by
  have small (x y : H) : 2 * ⟪x, W y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
    (young x (W y)).trans (by gcongr; exact hw _)
  have u := small (P v - M v) (P v - M v)
  have z := small (M v - R v) (M v - R v)
  have t := small (P v - M v) (M v - R v)
  have e : ⟪P v, W (M v)⟫ = ⟪M v, W (P v)⟫ := by
    rw [wm v, wp v, p.sym, m.sym, pm (W v)]
  have f : ⟪M v, W (R v)⟫ = ⟪R v, W (M v)⟫ := by
    rw [wm v, wr v, m.sym, r.sym, mr (W v)]
  simp only [map_sub, inner_sub_left, inner_sub_right] at u z t
  linarith

structure Test (H B : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B] where
  P : B → Op H
  R : B → Op H
  M : B → Op H
  p : ∀ i, Projection (P i)
  r : ∀ i, Projection (R i)
  m : ∀ i, Projection (M i)
  pm : ∀ i, Function.Commute (P i) (M i)
  mr : ∀ i, Function.Commute (M i) (R i)
  sumP : ∀ v, ∑ i, P i v = v
  sumR : ∀ v, ∑ i, R i v = v

namespace Test
variable (T : Test H B)

def K : Op H := ∑ i, (T.P i).comp (T.R i)
def err (v : H) : ℝ := (∑ i, ‖T.P i v - T.M i v‖ ^ 2) / 2
def errR (v : H) : ℝ := (∑ i, ‖T.M i v - T.R i v‖ ^ 2) / 2

lemma ip_K (x y : H) : ⟪x, T.K y⟫ = ∑ i, ⟪T.P i x, T.R i y⟫ := by
  simp only [K, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum, fun i => (T.p i).sym]

lemma contract (x : H) : ‖T.K x‖ ≤ ‖x‖ := by
  have h := sum_le_sum (s := univ) fun i _ => young (T.P i (T.K x)) (T.R i x)
  rw [← mul_sum, ← T.ip_K, sum_add_distrib] at h
  simp only [← real_inner_self_eq_norm_sq, Menu.energy T.p T.sumP, Menu.energy T.r T.sumR] at h
  simp only [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x, norm_nonneg (T.K x)]

def Compatible (W : Op H) := ∀ i, Function.Commute W (T.P i) ∧
  Function.Commute W (T.M i) ∧ Function.Commute W (T.R i)

theorem one_site {W : Op H} (hc : T.Compatible W) (hw : ∀ z, ‖W z‖ ≤ ‖z‖)
    (v : H) (er : T.errR v ≤ 2 * T.err v) :
    ⟪v, W v⟫ - ⟪v, T.K (W v)⟫ ≤ 6 * T.err v := by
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
  unfold errR err at er
  unfold err
  linarith

def product : List (Test H B) → Op H
  | [] => LinearMap.id
  | S :: l => S.K.comp (product l)

lemma product_contract (l : List (Test H B)) (v : H) : ‖product l v‖ ≤ ‖v‖ := by
  induction l with
  | nil => exact le_rfl
  | cons S l ih => exact (S.contract _).trans ih

lemma product_commute (l : List (Test H B)) (h : ∀ S ∈ l, T.Compatible S.K) :
    T.Compatible (product l) := by
  induction l with
  | nil => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons S l ih =>
    have hs := h S List.mem_cons_self
    have hl := ih (fun U hu => h U (List.mem_cons_of_mem _ hu))
    intro i
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simp only [product, LinearMap.comp_apply, (hl i).1 x, (hs i).1 (product l x)]
    · intro x
      simp only [product, LinearMap.comp_apply, (hl i).2.1 x, (hs i).2.1 (product l x)]
    · intro x
      simp only [product, LinearMap.comp_apply, (hl i).2.2 x, (hs i).2.2 (product l x)]

def Across (l : List (Test H B)) := l.Pairwise (fun S U => S.Compatible U.K)

theorem telescope {l : List (Test H B)} (h : Across l) (v : H)
    (good : ∀ S ∈ l, S.errR v ≤ 2 * S.err v) :
    ⟪v, v⟫ - ⟪v, product l v⟫ ≤ 6 * (l.map fun S => S.err v).sum := by
  induction l with
  | nil => simp [product]
  | cons S l ih =>
    obtain ⟨hs, hl⟩ := List.pairwise_cons.mp h
    have t := S.one_site (S.product_commute l hs) (product_contract l) v (good _ List.mem_cons_self)
    have u := ih hl (fun U hu => good U (List.mem_cons_of_mem _ hu))
    rw [product, LinearMap.comp_apply, List.map_cons, List.sum_cons]
    linarith

/-- Pair the two lists of outcome vectors in the same order. -/
def paired : List (Test H B) → H → H → ℝ
  | [], x, y => ⟪x, y⟫
  | S :: l, x, y => ∑ i, paired l (S.P i x) (S.R i y)

lemma pairing {l : List (Test H B)} (h : Across l) (x y : H) :
    paired l x y = ⟪x, product l y⟫ := by
  induction l generalizing x y with
  | nil => rfl
  | cons S l ih =>
    obtain ⟨hs, hl⟩ := List.pairwise_cons.mp h
    rw [product, LinearMap.comp_apply, S.ip_K, paired]
    refine sum_congr rfl fun i _ => ?_
    rw [ih hl, (S.product_commute l hs i).2.2 y]

theorem observed {l : List (Test H B)} (h : Across l) (v : H)
    (good : ∀ S ∈ l, S.errR v ≤ 2 * S.err v)
    {Z : Type*} [Fintype Z] (x y : Z → H)
    (hx : ∑ z, ‖x z‖ ^ 2 = 1) (hy : ∑ z, ‖y z‖ ^ 2 = 1)
    (refine_dist : ∑ z, ‖x z - y z‖ ^ 2 ≤ 2 * (⟪v, v⟫ - paired l v v)) :
    ((∑ z, |‖x z‖ ^ 2 - ‖y z‖ ^ 2|) / 2) ^ 2 ≤ 12 * (l.map fun S => S.err v).sum := by
  rw [pairing h] at refine_dist
  linarith [Reverse.tv_bound x y hx hy, telescope h v good]

end Test
end CHSH.Quantum.Shared.Batch
