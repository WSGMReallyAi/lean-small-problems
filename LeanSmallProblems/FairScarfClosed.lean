module

public import LeanSmallProblems.FairScarfGrid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A closed-set form of the finite selection lemma. We only use the
upper part of a cube, so an integral point can be scaled directly. -/
@[expose] public section
namespace FairMany.Scarf
open Set
variable {I : Type*} [Fintype I] {M : ℕ}

def Roof (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ 1 ≤ ∑ i, w i

lemma roof_closed : IsClosed {w : I → ℝ | Roof w} := by
  have a : IsClosed {w : I → ℝ | ∀ i, 0 ≤ w i ∧ w i ≤ 1} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    exact isClosed_Icc.preimage (continuous_apply i)
  exact a.inter (isClosed_le continuous_const
    (continuous_finsetSum _ (fun i _ ↦ continuous_apply i)))

noncomputable def scale (x : Grid I M) (i : I) : ℝ := (coord x i : ℝ) / M

lemma scales (m : 0 < M) (x : Grid I M) : Roof (scale x) := by
  have b : 0 < (M : ℝ) := by exact_mod_cast m
  constructor
  · intro i
    unfold scale
    exact ⟨by positivity,(div_le_one b).mpr (by exact_mod_cast coord_le x i)⟩
  unfold scale
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv,le_div_iff₀ b,one_mul]
  have a : M ≤ ∑ i, coord x i := x.property
  exact_mod_cast a

variable [Nonempty I] {C : I → Set (I → ℝ)}

def Near (C : I → Set (I → ℝ)) (e : ℝ) :=
  {x : I → I → ℝ | (∀ i, x i ∈ C i) ∧
    (∀ i j l, x i l ≤ x j l + e) ∧ ∀ i, ∑ l, x i l ≤ 1 + e}

theorem approx (a : ∀ w, Roof w → ∃ i, w ∈ C i ∧ 0 < w i)
    {e : ℝ} (p : 0 < e) : (Near C e).Nonempty := by
  obtain ⟨M,m⟩ := exists_nat_gt ((Fintype.card I : ℝ) / e)
  have t := (div_lt_iff₀ p).mp m
  have o : 0 < M := by
    by_contra! j
    rw [Nat.eq_zero_of_le_zero j,Nat.cast_zero,zero_mul] at t
    exact (Nat.cast_nonneg (α := ℝ) _).not_gt t
  have b : 0 < (M : ℝ) := by exact_mod_cast o
  choose c d g using fun x : Grid I M ↦ a (scale x) (scales o x)
  obtain ⟨f,v,u,_,s,h⟩ := grid c (fun x ↦ by
    by_contra! y
    have r := g x
    rw [scale,Nat.eq_zero_of_le_zero y,Nat.cast_zero,zero_div] at r
    exact lt_irrefl _ r)
  refine ⟨fun i ↦ scale (f i),fun i ↦ by simpa [u] using d (f i),?_,?_⟩
  · intro i j l
    have r : (coord (f i) l : ℝ) < coord (f j) l + (Fintype.card I : ℝ) :=
      by exact_mod_cast (h i l).1.trans_lt (h j l).2
    change (_ : ℝ) / M ≤ _ / M + e
    rw [div_le_iff₀ b,add_mul,div_mul_cancel₀ _ b.ne']
    linarith
  intro i
  have r : (∑ l, coord (f i) l) < M + Fintype.card I :=
    (Finset.sum_le_sum fun j _ ↦ (h i j).1).trans_lt s
  have z : (∑ l, (coord (f i) l : ℝ)) < M + (Fintype.card I : ℝ) := by exact_mod_cast r
  simp only [scale,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ b]
  linarith

end FairMany.Scarf
