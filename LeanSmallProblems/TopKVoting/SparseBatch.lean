module

public import LeanSmallProblems.TopKVoting.SparseOrders
public import LeanSmallProblems.TopKVoting.SparseBlock

/-! # One assignment for any specified set of zero labels

An action can idle, deliver directly, or relay between labels. An extra
unit is spent for each label in the set strictly before a direct delivery.
The net outputs and the budget constraints hold in the same assignment.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseBatch
open SparseBlock SparseOrders

abbrev Action (B : Block) := Option (B.A × Option B.A)
abbrev Plan (B : Block) := B.V → Action B → ℝ

variable (B : Block) (r : Bool) (U : Finset B.A)

open scoped Classical in
/-- Invalid actions count as idling. A relay has zero total net output. -/
def net (i : B.V) : Action B → B.A → ℝ
  | none => 0
  | some (a,none) => if 0 < B.key i a then Pi.single a 1 else 0
  | some (a,some b) =>
    if r = true ∧ 0 < B.key i a ∧ B.key i b ≤ B.key i a then
      Pi.single a 1 - Pi.single b 1 else 0

open scoped Classical in
def charge (i : B.V) : Action B → B.A → ℝ
  | some (a,none) => fun s =>
    if s ∈ U ∧ 0 < B.key i a ∧ B.key i a < B.key i s then 1 else 0
  | _ => 0

def total (f : Plan B) (a : B.A) := ∑ i, ∑ d, f i d * net B r i d a
def bill (f : Plan B) (s : B.A) := ∑ i, ∑ d, f i d * charge B U i d s

variable (w : B.V → ℝ) (g κ : B.A → ℝ)

structure Flow (f : Plan B) : Prop where
  nn : ∀ i d, 0 ≤ f i d
  budget : ∀ i, ∑ d, f i d = w i
  output : ∀ a, g a ≤ total B r f a
  fee : ∀ s, bill B U f s ≤ κ s

def vector (i : B.V) (d : Action B) : B.A ⊕ B.A → ℝ :=
  Sum.elim (net B r i d) (-charge B U i d)

def demand : B.A ⊕ B.A → ℝ := Sum.elim g (-κ)

lemma funded_iff :
    Funded (vector B r U) w (demand B g κ) ↔ ∃ f, Flow B r U w g κ f := by
  constructor
  · rintro ⟨f,hf,hw,h⟩
    refine ⟨f,hf,hw,fun a => h (.inl a),fun s => ?_⟩
    simpa only [vector,demand,Sum.elim_inr,Pi.neg_apply,mul_neg,sum_neg_distrib,
      neg_le_neg_iff,bill] using h (.inr s)
  rintro ⟨f,h⟩
  refine ⟨f,h.nn,h.budget,?_⟩
  rintro (a|s)
  · exact h.output a
  simpa only [vector,demand,Sum.elim_inr,Pi.neg_apply,mul_neg,sum_neg_distrib,
    neg_le_neg_iff,bill] using h.fee s

def score (X p : B.A → ℝ) (i : B.V) (d : Action B) :=
  (∑ a, X a * net B r i d a) - ∑ s, p s * charge B U i d s

def Valid := ∀ X p : B.A → ℝ, (∀ a, 0 ≤ X a) → (∀ s, 0 ≤ p s) →
  ∀ M : B.V → ℝ, (∀ i d, score B r U X p i d ≤ M i) →
    ∑ a, g a * X a ≤ (∑ i, w i * M i) + ∑ s, κ s * p s

lemma pair (c : B.A ⊕ B.A → ℝ) (i : B.V) (d : Action B) :
    ∑ j, c j * vector B r U i d j =
    score B r U (fun a => c (.inl a)) (fun s => c (.inr s)) i d := by
  simp [Fintype.sum_sum_type,vector,score,sub_eq_add_neg]

lemma target (c : B.A ⊕ B.A → ℝ) :
    ∑ j, c j * demand B g κ j =
    (∑ a, g a * c (.inl a)) - ∑ s, κ s * c (.inr s) := by
  simp [Fintype.sum_sum_type,demand,mul_comm,sub_eq_add_neg]

theorem flow_iff (hw : ∀ i, 0 ≤ w i) :
    (∃ f, Flow B r U w g κ f) ↔ Valid B r U w g κ := by
  rw [← funded_iff,exact_iff _ _ _ hw]
  simp_rw [pair,target,sub_le_iff_le_add]
  constructor
  · intro h X p hX hp M hM
    exact h (Sum.elim X p) (by rintro (a|s) <;> [exact hX a; exact hp s]) M hM
  intro h c hc M hM
  exact h _ _ (fun a => hc (.inl a)) (fun s => hc (.inr s)) M hM

lemma idle (X p : B.A → ℝ) (i) : score B r U X p i none = 0 := by
  simp [score,net,charge]

lemma direct (X p : B.A → ℝ) (i a) (ha : 0 < B.key i a) :
    score B r U X p i (some (a,none)) =
    X a - ∑ s ∈ U, if B.key i a < B.key i s then p s else 0 := by
  classical
  simp only [score,net,charge,ha,true_and,Pi.single_apply,mul_ite,
    mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [← sum_filter]
  simp [sum_filter,ite_and]

lemma relay (X p : B.A → ℝ) (i a b) (hr : r = true) (ha : 0 < B.key i a)
    (hb : B.key i b ≤ B.key i a) :
    score B r U X p i (some (a,some b)) = X a - X b := by
  classical
  simp [score,net,charge,hr,ha,hb,Pi.single_apply,mul_sub,sum_sub_distrib]

lemma score_le (X p : B.A → ℝ) (M : B.V → ℝ) :
    (∀ i d, score B r U X p i d ≤ M i) ↔
      (∀ i, 0 ≤ M i) ∧
      (∀ i a, 0 < B.key i a →
        X a - (∑ s ∈ U, if B.key i a < B.key i s then p s else 0) ≤ M i) ∧
      (r = true → ∀ i a b, 0 < B.key i a → B.key i b ≤ B.key i a → X a - X b ≤ M i) := by
  classical
  constructor
  · intro h
    exact ⟨fun i => (idle B r U X p i).symm.le.trans (h i _),
      fun i a ha => (direct B r U X p i a ha).symm.le.trans (h i _),
      fun hr i a b ha hb => (relay B r U X p i a b hr ha hb).symm.le.trans (h i _)⟩
  rintro ⟨h0,h,h'⟩ i (_|⟨a,_|b⟩)
  · rw [idle]; exact h0 i
  · by_cases ha : 0 < B.key i a
    · rw [direct _ _ _ _ _ _ _ ha]; exact h i a ha
    simpa [score,net,charge,ha] using h0 i
  by_cases ha : r = true ∧ 0 < B.key i a ∧ B.key i b ≤ B.key i a
  · rw [relay _ _ _ _ _ _ _ _ ha.1 ha.2.1 ha.2.2]
    exact h' ha.1 i a b ha.2.1 ha.2.2
  simpa [score,net,charge,ha] using h0 i

end TopKVoting.SparseBatch
