module

public import LeanSmallProblems.FairStockOrbit
import Mathlib.Tactic.Linarith

/-! For one trial allocation, the same distribution on the agents
will price its losses relative to all earlier optima. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]


def Fell (u : I → Set G → R) (X Y : I → Set G) :=
  {j | u j (Y j) < u j (X j)}

open Classical in
noncomputable def part (v : I → ℝ) (S : Set I) (i : I) :=
  if i ∈ S then v i else 0

noncomputable def weight (v : I → ℝ) (S : Set I) :=
  ∑ i, part v S i

noncomputable def fees (p : I → Set G → ℝ) (Y : I → Set G) :=
  fun i ↦ p i (Y i)

noncomputable def ratio (p : I → Set G → ℝ) (Y : I → Set G) :=
  fun i ↦ p i (Y i) / total p Y

omit [Fintype I] in
lemma part_mem (v : I → ℝ) (h : i ∈ S) : part v S i = v i := by simp [part,h]

omit [Fintype I] in
lemma part_out (v : I → ℝ) (h : i ∉ S) : part v S i = 0 := by simp [part,h]

lemma weight_ratio (p : I → Set G → ℝ) (Y : I → Set G) (S : Set I) :
    weight (ratio p Y) S = weight (fees p Y) S / total p Y := by
  unfold weight
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ S
  · rw [part_mem _ h,part_mem _ h]; exact div_eq_mul_inv _ _
  rw [part_out _ h,part_out _ h,zero_mul]

lemma continuous_weight (S : Set I) : Continuous fun v : I → ℝ ↦ weight v S := by
  unfold weight
  apply continuous_finsetSum
  intro i _
  by_cases e : i ∈ S
  · simp only [part_mem _ e]; exact continuous_apply i
  simp only [part_out _ e]; exact continuous_const

theorem Gauge.miss (g : Gauge u p L) (X Y : I → Set G) :
    total p Y ≤ total p X + weight (fees p Y) (Fell u X Y) := by
  unfold total weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases d : i ∈ Fell u X Y
  · rw [part_mem _ d]
    exact le_add_of_nonneg_left (g.positive _ _).le
  rw [part_out _ d,add_zero]
  exact g.weak (le_of_not_gt d)

theorem Gauge.grant (g : Gauge u p L) (m : Meets u Y Z) (b : Improves u Y Z S) :
    total p Z * L + weight (fees p Y) S * L ≤ total p Y * L + total p Y := by
  unfold total weight
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases d : i ∈ S
  · rw [part_mem _ d]
    unfold fees
    linarith [g.step (b i d)]
  rw [part_out _ d,zero_mul,add_zero]
  exact (mul_le_mul_of_nonneg_right (g.weak (m i)) g.pos.le).trans
    (le_add_of_nonneg_right (g.positive _ _).le)

end FairMany.Tariff
