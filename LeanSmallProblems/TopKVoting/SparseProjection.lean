module

public import LeanSmallProblems.TopKVoting.SparseAccounting
public import LeanSmallProblems.TopKVoting.SparseHeights

/-! # Projecting a plan to ordinary deliveries

Erase the negative endpoints of relays, and send idle mass to the first
name. In every set of names the excess delivery and the mass sent
strictly past that set and the distinguished zero share one budget.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseProjection
open SparseBlock SparseBatch SparseCoalitions SparseAccounting

abbrev Table (B : Block) := B.V → B.A → ℝ

variable (B : Block)

def After (s : B.A) (U : Finset B.A) (i : B.V) (a : B.A) :=
  B.key i a < B.key i s ∧ ∀ b ∈ U, B.key i a < B.key i b

def marginal (f : Table B) (a : B.A) := ∑ i, f i a

open scoped Classical in
def passed (s : B.A) (f : Table B) (U : Finset B.A) :=
  ∑ i, ∑ a, if After B s U i a then f i a else 0

structure Assign (w : B.V → ℝ) (f : Table B) : Prop where
  nn : ∀ i a, 0 ≤ f i a
  budget : ∀ i, ∑ a, f i a = w i
  support : ∀ i a, B.key i a = 0 → f i a = 0

structure Covers (s : B.A) (w : B.V → ℝ) (g : B.A → ℝ)
    (h : ℝ) (f : Table B) extends Assign B w f where
  output : ∀ a, g a ≤ marginal B f a
  cut : ∀ U, passed B s f U + ∑ a ∈ U, (marginal B f a - g a) ≤ h

def head (i : B.V) := (B.first i).choose

def tip (i : B.V) : Action B → B.A
  | none => head B i
  | some (a,_) => if 0 < B.key i a then a else head B i

open scoped Classical in
def project (P : Plan B) : Table B := fun i a =>
  ∑ d, if tip B i d = a then P i d else 0

lemma seen (i d) : 0 < B.key i (tip B i d) := by
  have h : 0 < B.key i (head B i) := (B.first i).choose_spec.1
  rcases d with _|⟨a,b⟩
  · exact h
  rw [tip]
  split <;> assumption

lemma projected (P : Plan B) (v : B.V → B.A → ℝ) (i : B.V) :
    (∑ a, project B P i a * v i a) = ∑ d, P i d * v i (tip B i d) := by
  classical
  simp only [project,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

open scoped Classical in
lemma dominates (i d a) :
    net B true i d a ≤ if tip B i d = a then 1 else 0 := by
  classical
  rcases d with _|⟨u,_|b⟩
  · simp only [net,Pi.zero_apply]; split <;> norm_num
  · by_cases hu : 0 < B.key i u
    · simp [net,tip,hu,Pi.single_apply,eq_comm]
    simp only [net,ite_eq_right hu,Pi.zero_apply]
    split <;> norm_num
  rw [net]
  split
  · next h =>
      have he : tip B i (some (u,some b)) = u := by simp [tip,h.2.1]
      rw [he,Pi.sub_apply]
      refine (sub_le_self _ ?_).trans_eq ?_
      · simp only [Pi.single_apply]; split <;> norm_num
      simp [Pi.single_apply,eq_comm]
  simp only [Pi.zero_apply]; split <;> norm_num

open scoped Classical in
lemma one_cut (s : B.A) (U : Finset B.A) (i d) :
    (if After B s U i (tip B i d) then (1:ℝ) else 0) +
      (if tip B i d ∈ U then (1:ℝ) else 0) ≤
      charge B {s} i d s + lost B true i d + ∑ a ∈ U, net B true i d a := by
  classical
  have one (a : B.A) : (if After B s U i a then (1:ℝ) else 0) +
      (if a ∈ U then (1:ℝ) else 0) ≤ 1 := by
    by_cases hu : a ∈ U
    · have ht : ¬After B s U i a := fun h => (lt_irrefl _ (h.2 a hu))
      simp [ht,hu]
    simp [hu]; split <;> norm_num
  rcases d with _|⟨a,_|b⟩
  · simpa [charge,lost,net] using one (tip B i none)
  · by_cases ha : 0 < B.key i a
    · have h (a : B.A) : (∑ u ∈ U, (Pi.single a 1 : B.A → ℝ) u) =
          if a ∈ U then 1 else 0 := by simp [Pi.single_apply]
      simp only [tip,ha,↓reduceIte,charge,mem_singleton,true_and,lost,net,h]
      have hh : (∑ u, (Pi.single a 1 : B.A → ℝ) u) = 1 := by simp [Pi.single_apply]
      rw [hh,sub_self,add_zero]
      apply add_le_add_left
      split
      · next h' => simp [h'.1]
      split <;> norm_num
    simpa [charge,lost,net,ha] using one (tip B i (some (a,none)))
  rw [SparseAccounting.relay,show charge B {s} i (some (a,some b)) = 0 from rfl,net]
  by_cases h : true = true ∧ 0 < B.key i a ∧ B.key i b ≤ B.key i a
  · rw [ite_eq_left h]
    have he : tip B i (some (a,some b)) = a := by simp [tip,h.2.1]
    rw [he]
    simp only [Pi.zero_apply,zero_add,Pi.sub_apply,sum_sub_distrib]
    have hh (a : B.A) : (∑ u ∈ U, (Pi.single a 1 : B.A → ℝ) u) =
        if a ∈ U then 1 else 0 := by simp [Pi.single_apply]
    rw [hh,hh]
    by_cases hb : b ∈ U
    · have ht : ¬After B s U i a := fun ht => (not_lt.mpr h.2.2) (ht.2 b hb)
      simp [hb,ht]
    simp only [ite_eq_right hb,sub_zero]
    exact add_le_add (by split <;> norm_num) le_rfl
  rw [ite_eq_right h]
  simpa using one (tip B i (some (a,some b)))

variable {B} {P : Plan B} {w : B.V → ℝ} {g : B.A → ℝ} {h : ℝ} {s : B.A}
  {κ : B.A → ℝ}

lemma assign (hf : Flow B true {s} w g κ P) : Assign B w (project B P) := by
  classical
  constructor
  · exact fun i a => sum_nonneg fun d _ => by split <;> [apply hf.nn;exact le_rfl]
  · intro i
    simpa [hf.budget] using projected B P (fun _ _ => 1) i
  intro i a ha
  have he (d) : tip B i d ≠ a := fun ht => by
    have hu := seen B i d
    rw [ht,ha] at hu
    exact (lt_irrefl _ hu)
  simp [project,he]

lemma dom (hf : Flow B true {s} w g κ P) (a : B.A) :
    g a ≤ marginal B (project B P) a := by
  classical
  refine (hf.output a).trans (sum_le_sum fun i _ => sum_le_sum fun d _ => ?_)
  simpa [mul_ite] using mul_le_mul_of_nonneg_left (dominates B i d a) (hf.nn i d)

open scoped Classical in
lemma in_set (B : Block) (P : Plan B) (U : Finset B.A) :
    (∑ i, ∑ d, P i d * (if tip B i d ∈ U then (1:ℝ) else 0)) =
      ∑ a ∈ U, marginal B (project B P) a := by
  classical
  unfold marginal
  rw [sum_comm (s := U)]
  refine sum_congr rfl fun i _ => ?_
  have he := projected B P (fun _ a => if a ∈ U then 1 else 0) i
  have hh : univ.filter (fun a => a ∈ U) = U := by ext; simp
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,hh] using he.symm

lemma sum_net (B : Block) (P : Plan B) (U : Finset B.A) :
    (∑ i, ∑ d, P i d * ∑ a ∈ U, net B true i d a) =
      ∑ a ∈ U, total B true P a := by
  unfold total
  rw [sum_comm (s := U)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  exact sum_comm

open scoped Classical in
theorem project_cuts (hf : Flow B true {s} w g (capacity B w h g) P) :
    Covers B s w g h (project B P) := by
  classical
  refine ⟨assign hf,dom hf,fun U => ?_⟩
  have h1 := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun d _ =>
    mul_le_mul_of_nonneg_left (one_cut B s U i d) (hf.nn i d)
  have h2 : (∑ i, ∑ d, P i d * if After B s U i (tip B i d) then (1:ℝ) else 0) =
      passed B s (project B P) U := by
    unfold passed
    refine sum_congr rfl fun i _ => ?_
    have he := projected B P (fun i a => if After B s U i a then 1 else 0) i
    simpa only [mul_ite,mul_one,mul_zero] using he.symm
  simp only [mul_add,sum_add_distrib,h2,in_set,sum_net] at h1
  change passed B s (project B P) U + _ ≤ bill B {s} P s + unused B true P + _ at h1
  have h3 : (∑ a ∈ U, (total B true P a - g a)) ≤ excess B true P g :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) fun a _ _ => sub_nonneg.mpr (hf.output a)
  have h4 := (bounds hf s).2
  rw [split_deficit hf] at h4
  rw [sum_sub_distrib] at h3 ⊢
  linarith only [h1,h3,h4]

end TopKVoting.SparseProjection
