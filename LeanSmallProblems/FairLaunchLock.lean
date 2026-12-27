module

public import LeanSmallProblems.FairLaunchCommon
import Mathlib.Tactic.Linarith

/-! A strict gain by the leading payer consumes at least one unit
of reserve even if all other payments are replaced by any weakly
better offers or by arbitrary strict improvements over a shared floor. -/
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

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

lemma Lead.total_le (h : Lead p W j) :
    total p W ≤ (Fintype.card I : ℝ) * p j (W j) := by
  simpa only [total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i)

theorem Lead.saving (h : Lead p W j) (g : Gauge u p L)
    (m : Meets u W X) (a : u j (W j) < u j (X j)) :
    total p X * L + Fintype.card I * total p W < total p W * L := by
  have t := mul_le_mul_of_nonneg_left h.total_le
    (show (0 : ℝ) ≤ Fintype.card I by positivity)
  have e := mul_lt_mul_of_pos_right g.high (g.positive j (W j))
  linarith [mul_le_mul_of_nonneg_right (g.save m j) g.pos.le,g.step a]

theorem Lead.stop (h : Lead p W j) (g : Gauge u p L)
    (m : Meets u W X) (a : u j (W j) < u j (X j))
    (w : Level u p r W) (e : Shelf u p r F)
    (y : Feasible Y) (b : Keeps u F X Y) :
    (Free Y).ncard < r := by
  by_contra! d
  have l : Live u Y :=
    fun i ↦ (b i).elim (fun q ↦ ((w.live i).trans_le (m i)).trans_le q)
      (fun q ↦ (e.live i).trans q)
  have c := g.quote (X := X) le_rfl
    (fun i ↦ (e.quoted i).le g w.feasible w.live w.room) b
  exact (mul_le_mul_of_nonneg_right (w.best Y y l d) g.pos.le).not_gt
    (c.trans_lt (h.saving g m a))

structure Launch (u : I → Set G → R) (p : I → Set G → ℝ) (K : I → ℕ)
    (P₀ : (I → Set G) → I → (I → Set G) → Prop) (r : ℕ)
    (W X : I → Set G) (j i : I) : Prop extends Advance u P₀ K W X j i where
  before : Level u p r W
  lead : Lead p W j

theorem Launch.stop (l : Launch u p K P₀ r W X j i)
    (g : Gauge u p L) (e : Shelf u p r F) (y : Feasible Y) (b : Keeps u F X Y) :
    (Free Y).ncard < r :=
  l.lead.stop g l.meet l.gain l.before e y b

theorem Launch.base (l : Launch u p K P₀ r W X j i) (e : Shelf u p r F) :
    Meets u F X := fun a ↦ (e.base l.before le_rfl a).trans (l.meet a)

theorem Launch.arms (l : Launch u p K P₀ r W X j i) (e : Shelf u p r F) :
    insert j (Strong u F W) ⊆ Strong u F X := by
  rintro b ((rfl : b = j)|h)
  · exact (e.base l.before le_rfl b).trans_lt l.gain
  exact lt_of_lt_of_le h (l.meet b)

end FairMany.Tariff
