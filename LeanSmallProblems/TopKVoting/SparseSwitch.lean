module

public import LeanSmallProblems.TopKVoting.SparseTerminal

/-! # Two reported columns per ballot with a reference-dependent reassignment

An allowance is paid only when the second selected column follows
the zero.  The reassignment preserves the weighted marginals of both
columns. It need not preserve them inside any one group of voters.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseSwitch
open SparseBlock SparseTerminal

variable (B : Block) (a b : B.V → B.A)

def risk (s : B.A) (i : B.V) := B.key i (b i) < B.key i s

/-- The two endpoint weights have the same marginals as the fixed split p. -/
def Same (p z : B.V → ℝ) : Prop :=
  ∀ X : B.A → ℝ, (∑ i, B.w i * z i * X (a i)) = (∑ i, B.w i * p i * X (a i)) ∧
    (∑ i, B.w i * z i * X (b i)) = (∑ i, B.w i * p i * X (b i))

def gain (p : B.V → ℝ) (X : B.A → ℝ) :=
  (∑ i, B.w i * p i * X (a i)) + ∑ i, B.w i * (1 - p i) * X (b i)

variable {B a b} {p z : B.V → ℝ} {s : B.A} {h : ℝ}

lemma same_gain (hs : Same B a b p z) (X : B.A → ℝ) :
    gain B a b p X = gain B a b z X := by
  obtain ⟨ha,hb⟩ := hs X
  unfold gain
  simp only [mul_sub,mul_one,sub_mul,sum_sub_distrib,ha,hb]

open scoped Classical in
def Charge (B : Block) (b : B.V → B.A) (s : B.A) (z : B.V → ℝ) :=
  ∑ i ∈ univ.filter (risk B b s), B.w i * (1 - z i)

theorem row (ha : ∀ i, 0 < B.key i (a i) ∧ ∀ s, B.key i s ≤ B.key i (a i))
    (hb : ∀ i, 0 < B.key i (b i)) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    (hs : Same B a b p z) (hh : Charge B b s z ≤ h) :
    gain B a b p (B.x s) ≤ (∑ i, B.w i * B.I i s) + h * B.p s := by
  classical
  rw [same_gain hs]
  have hi (i) : B.x s (b i) ≤ B.I i s + if risk B b s i then B.p s else 0 := by
    split
    · exact sub_le_iff_le_add.mp (B.ref i s (b i) (hb i))
    next hn =>
      rw [add_zero]
      exact B.front _ _ _ (hb i) (le_of_not_gt hn)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (B.p0 _)))
  rw [gain,Charge,sum_filter,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (B.front i s (a i) (ha i).1 ((ha i).2 s))
    (mul_nonneg (B.w0 i) (hz i).1)
  have h2 := mul_le_mul_of_nonneg_left (hi i)
    (mul_nonneg (B.w0 i) (sub_nonneg.mpr (hz i).2))
  split_ifs at h2 ⊢ <;> linarith only [h1,h2]

theorem reassignment (ha : ∀ i, 0 < B.key i (a i) ∧ ∀ s, B.key i s ≤ B.key i (a i))
    (hb : ∀ i, 0 < B.key i (b i)) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (lift : ∀ s, ∃ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧
      Same B a b p z ∧ Charge B b s z ≤ h) :
    gain B a b p (mass B) ≤ B.E + h * B.b := by
  have hs (s) : gain B a b p (B.x s) ≤ (∑ i, B.w i * B.I i s) + h * B.p s := by
    obtain ⟨z,hz,he,hc⟩ := lift s
    exact row ha hb hz he hc
  have hL := sum_le_sum (s := univ) fun s _ => hs s
  rw [sum_add_distrib,← mul_sum] at hL
  change _ ≤ _ + h * B.b at hL
  have hg : B.W * B.b + gain B a b p (mass B) ≤ ∑ s, gain B a b p (B.x s) := by
    unfold gain Block.W
    rw [sum_add_distrib,sum_comm (f := fun s i => B.w i * p i * B.x s (a i)),
      sum_comm (f := fun s i => B.w i * (1 - p i) * B.x s (b i)),sum_mul,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum,← mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (column B (a i)) (mul_nonneg (B.w0 i) (hp i).1)
    have h2 := mul_le_mul_of_nonneg_left (column B (b i))
      (mul_nonneg (B.w0 i) (sub_nonneg.mpr (hp i).2))
    linarith only [h1,h2]
  rw [energy]
  linarith only [hg,hL]

end TopKVoting.SparseSwitch
