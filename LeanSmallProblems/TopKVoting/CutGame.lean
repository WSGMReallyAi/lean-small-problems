module

public import LeanSmallProblems.TopKVoting.SparseOrders
public import LeanSmallProblems.TopKVoting.SparseIntegral

/-! # An assignment theorem with simultaneous order cuts

A seat i has budget w i and can pick a name by action d. Beneficiary a
counts toward its own quota and every set that a can leave along an
allowed comparison. No transitivity, totality, or nonempty list is
required for the comparison relation.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.CutGame
open SparseOrders

variable {A V D : Type} [Fintype A] [Fintype V] [Fintype D]

structure Game (A V D : Type) where
  pick : V → D → A
  edge : V → A → A → Prop

variable (G : Game A V D) (s : A) (w : V → ℝ) (Q g : A → ℝ) (h : ℝ)

def Leaves (i : V) (a : A) (T : Finset A) := a ∈ T ∧ ∃ b ∉ T, G.edge i a b

open scoped Classical in
def good (i : V) (a : A) (T : Finset A) : ℝ := if Leaves G i a T then 1 else 0

/- Only cuts T omitting s are needed. -/
open scoped Classical in
structure Plan (f : V → D → ℝ) : Prop where
  nn : ∀ i d, 0 ≤ f i d
  budget : ∀ i, ∑ d, f i d = w i
  output : ∀ a, g a ≤ ∑ i, ∑ d, f i d * (if G.pick i d = a then 1 else 0 : ℝ)
  cuts : ∀ T, s ∉ T → (∑ a ∈ T, Q a) - h ≤
    ∑ i, ∑ d, f i d * good G i (G.pick i d) T

def Test (P : ℝ) (X Y : A → ℝ) (M : V → ℝ) :=
  0 ≤ P ∧ X s = 0 ∧ (∀ a, 0 ≤ X a) ∧ (∀ a, X a ≤ P) ∧ (∀ a, 0 ≤ Y a) ∧
  (∀ i d, Y (G.pick i d) ≤ M i) ∧
  (∀ i d b, G.edge i (G.pick i d) b → Y (G.pick i d) + X (G.pick i d) - X b ≤ M i)

def Valid := ∀ P X Y M, Test G s P X Y M →
  (∑ a, Q a * X a) + (∑ a, g a * Y a) ≤ (∑ i, w i * M i) + h * P

open scoped Classical in
def move (i : V) (d : D) : A ⊕ Finset A → ℝ := Sum.elim
  (fun a => if G.pick i d = a then 1 else 0)
  (fun T => if s ∈ T then 0 else good G i (G.pick i d) T)

open scoped Classical in
def need : A ⊕ Finset A → ℝ := Sum.elim g
  (fun T => if s ∈ T then 0 else (∑ a ∈ T, Q a) - h)

omit [Fintype A] in
lemma funds : Funded (move G s) w (need s Q g h) ↔ ∃ f, Plan G s w Q g h f := by
  classical
  constructor
  · rintro ⟨f,hf,hw,hx⟩
    refine ⟨f,hf,hw,fun a => hx (.inl a),fun T ht => ?_⟩
    simpa [move,need,ht] using hx (.inr T)
  rintro ⟨f,hf⟩
  refine ⟨f,hf.nn,hf.budget,?_⟩
  rintro (a|T)
  · exact hf.output a
  by_cases ht : s ∈ T
  · simp [move,need,ht]
  simpa [move,need,ht] using hf.cuts T ht

variable (c : A ⊕ Finset A → ℝ)

open scoped Classical in
def lift (a : A) : ℝ := ∑ T : Finset A, if s ∉ T ∧ a ∈ T then c (.inr T) else 0

open scoped Classical in
lemma price_total :
    (∑ j, c j * need s Q g h j) =
      (∑ a, Q a * lift s c a) + (∑ a, g a * c (.inl a)) -
        h * (∑ T, if s ∈ T then 0 else c (.inr T)) := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [need,Sum.elim_inr,Sum.elim_inl,lift,mul_sum]
  rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset (Finset A)))]
  rw [show (∑ a, c (.inl a) * g a) = ∑ a, g a * c (.inl a) from
    sum_congr rfl fun _ _ => mul_comm _ _,add_comm,add_sub_right_comm,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : s ∈ T
  · simp [ht]
  simp only [ht,↓reduceIte,not_false_eq_true,true_and,mul_sub,mul_sum,mul_ite,mul_zero,
    ← sum_filter]
  have hh : univ.filter (fun a => a ∈ T) = T := by ext; simp
  rw [hh,mul_comm h]
  exact congrArg (· - c (.inr T) * h) (sum_congr rfl fun _ _ => mul_comm _ _)

open scoped Classical in
def bonus (i : V) (a : A) := ∑ T, c (.inr T) * if s ∈ T then 0 else good G i a T

omit [Fintype V] [Fintype D] in
lemma price_move (i d) : (∑ j, c j * move G s i d j) =
    c (.inl (G.pick i d)) + bonus G s c i (G.pick i d) := by
  classical
  rw [Fintype.sum_sum_type]
  simp [move,bonus]

omit [Fintype V] [Fintype D] in
lemma payoff (hc : ∀ j, 0 ≤ c j) (i a b) (hb : G.edge i a b) :
    lift s c a - lift s c b ≤ bonus G s c i a := by
  classical
  rw [lift,lift,← sum_sub_distrib]
  refine sum_le_sum fun T _ => ?_
  have hx := hc (.inr T)
  by_cases hs : s ∈ T
  · simp [hs]
  by_cases ha : a ∈ T
  · by_cases hu : b ∈ T
    · simp [hs,ha,hu,good]; split <;> simp [hx]
    have he : Leaves G i a T := ⟨ha,b,hu,hb⟩
    simp [hs,ha,hu,good,he]
  have he : ¬Leaves G i a T := fun h => ha h.1
  simp [hs,ha,good,he]; split <;> simp [hx]

theorem assign [Nonempty D] (hw : ∀ i, 0 ≤ w i) (ht : Valid G s w Q g h) :
    ∃ f, Plan G s w Q g h f := by
  classical
  rw [← funds,exact_iff _ _ _ hw]
  intro v hv M hm
  let P : ℝ := ∑ T, if s ∈ T then 0 else v (.inr T)
  have h1 i d := (price_move G s v i d).symm.le.trans (hm i d)
  have h2 : Test G s P (lift s v) (fun a => v (.inl a)) M := by
    refine ⟨sum_nonneg fun T _ => ?_,?_,?_,?_,fun a => hv _,?_,?_⟩
    · split <;> [exact le_rfl;apply hv]
    · simp [lift]
    · exact fun a => sum_nonneg fun T _ => by split <;> [apply hv;exact le_rfl]
    · intro a; apply sum_le_sum; intro T _
      by_cases hh : s ∈ T
      · simp [hh]
      simp only [hh,not_false_eq_true,true_and,↓reduceIte]
      split <;> [exact le_rfl;apply hv]
    · intro i d
      refine le_trans (le_add_of_nonneg_right ?_) (h1 i d)
      refine sum_nonneg fun T _ => mul_nonneg (hv _) ?_
      simp only [good]
      split_ifs <;> norm_num
    intro i d b hb
    linarith only [h1 i d,payoff G s v hv i _ _ hb]
  rw [price_total]
  exact sub_le_iff_le_add.mpr (ht _ _ _ _ h2)

end TopKVoting.CutGame
