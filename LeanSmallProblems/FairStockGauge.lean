module

public import LeanSmallProblems.FairFacePools
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare all reserve levels on a common scale. A single extra good
suffices to gain more than the total cost of any number of strict
payments quoted at that level. -/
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

structure Gauge (u : I → Set G → R) (p : I → Set G → ℝ) (L : ℝ) : Prop where
  positive : ∀ i A, 0 < p i A
  weak : ∀ ⦃i A B⦄, u i A ≤ u i B → p i B ≤ p i A
  step : ∀ ⦃i A B⦄, u i A < u i B → p i B * L ≤ p i A
  high : (Fintype.card I : ℝ) * Fintype.card I + 1 < L

noncomputable def total (p : I → Set G → ℝ) (X : I → Set G) : ℝ :=
  ∑ i, p i (X i)

lemma Gauge.one (g : Gauge u p L) : 1 < L :=
  lt_of_le_of_lt (by have := mul_self_nonneg (Fintype.card I : ℝ); linarith) g.high

lemma Gauge.pos (g : Gauge u p L) : 0 < L := one_pos.trans g.one

lemma Gauge.down (g : Gauge u p L) (s : u i A < u i B) : p i B < p i A := by
  have h := mul_lt_mul_of_pos_left g.one (g.positive i B)
  rw [mul_one] at h
  exact h.trans_le (g.step s)

lemma Gauge.at_most (g : Gauge u p L) (X : I → Set G) (i) : p i (X i) ≤ total p X :=
  Finset.single_le_sum (f := fun j ↦ p j (X j)) (fun _ _ ↦ (g.positive _ _).le)
    (Finset.mem_univ i)

lemma Gauge.total_pos [Nonempty I] (g : Gauge u p L) (X : I → Set G) : 0 < total p X :=
  Finset.sum_pos (fun _ _ ↦ g.positive _ _) Finset.univ_nonempty

lemma Gauge.save (g : Gauge u p L) (m : Meets u Y Z) (i : I) :
    total p Z + p i (Y i) ≤ total p Y + p i (Z i) := by
  classical
  have h : ∑ l ∈ Finset.univ.erase i, p l (Z l) ≤
      ∑ l ∈ Finset.univ.erase i, p l (Y l) :=
    Finset.sum_le_sum (fun l _ ↦ g.weak (m l))
  have b (X : I → Set G) :
      ∑ l ∈ Finset.univ.erase i, p l (X l) + p i (X i) = total p X :=
    Finset.sum_erase_add Finset.univ (fun l ↦ p l (X l)) (Finset.mem_univ i)
  linarith [b Y,b Z]

theorem Gauge.quote (g : Gauge u p L) (h : total p X ≤ a₀) (b : ∀ i, p i (F i) ≤ b₀)
    (y : Keeps u F X Y) :
    total p Y * L ≤ a₀ * L + Fintype.card I * b₀ := by
  have t (i) : p i (Y i) * L ≤ p i (X i) * L + b₀ := by
    have o := (g.positive i _).le.trans (b i)
    rcases y i with d|d
    · exact (mul_le_mul_of_nonneg_right (g.weak d) g.pos.le).trans (le_add_of_nonneg_right o)
    exact ((g.step d).trans (b i)).trans (le_add_of_nonneg_left
      (mul_pos (g.positive _ _) g.pos).le)
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ t i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at s
  exact s.trans (add_le_add_left (mul_le_mul_of_nonneg_right h g.pos.le) _)

end FairMany.Tariff
