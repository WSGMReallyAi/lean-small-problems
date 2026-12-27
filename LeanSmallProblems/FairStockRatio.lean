module

public import LeanSmallProblems.FairStockWeight
import Mathlib.Tactic.Linarith

/-! The set of people losing against any earlier optimum outweighs
each group that can be boosted while keeping the required reserve.
The error in the finite-scale comparison is uniform in both groups. -/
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

variable [Nonempty I]

lemma Gauge.ratio_one (g : Gauge u p L) (Y : I → Set G) :
    ∑ i, ratio p Y i = 1 := by
  simp only [ratio,div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (g.total_pos Y).ne'

lemma Gauge.ratio_range (g : Gauge u p L) (Y : I → Set G) (i : I) :
    ratio p Y i ∈ Icc 0 1 :=
  ⟨(div_pos (g.positive _ _) (g.total_pos _)).le,
    (div_le_one (g.total_pos _)).mpr (g.at_most _ _)⟩

lemma Gauge.ratio_small (g : Gauge u p L) (a : 1 ≤ e * L)
    (h : a₀ * L ≤ total p Y) : a₀ / total p Y ≤ e := by
  rw [div_le_iff₀ (g.total_pos _)]
  apply le_of_mul_le_mul_right _ g.pos
  linarith [mul_le_mul_of_nonneg_right a (g.total_pos Y).le]

lemma Level.cheap (x : Level u p t X) (g : Gauge u p L) (a : 1 ≤ e * L)
    (y : Feasible Y) (l : Live u Y) (f : t ≤ (Free Y).ncard)
    (h : u i (X i) < u i (Y i)) : ratio p Y i ≤ e :=
  g.ratio_small a ((g.step h).trans ((g.at_most X _).trans (x.best _ y l f)))

variable [Finite G]

theorem Level.outweigh (x : Level u p t X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (a : 1 ≤ e * L)
    (y : Feasible Y) (l : Live u Y) (b : S.ncard + t ≤ (Free Y).ncard) :
    weight (ratio p Y) S ≤ weight (ratio p Y) (Fell u X Y) + e := by
  obtain ⟨Z,z,m,h,r⟩ := boost_reserve hu y b
  have v := x.best Z z (fun j ↦ (l j).trans_le (m j)) r
  have o : (weight (fees p Y) S - weight (fees p Y) (Fell u X Y)) * L ≤ total p Y := by
    have k := (g.miss X Y).trans (add_le_add_left v _)
    linarith [mul_le_mul_of_nonneg_right k g.pos.le,g.grant m h]
  have n := g.ratio_small a o
  rw [sub_div,← weight_ratio,← weight_ratio] at n
  exact sub_le_iff_le_add'.mp n

end FairMany.Tariff
