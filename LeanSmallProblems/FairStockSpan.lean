module

public import LeanSmallProblems.FairStockMix
import Mathlib.Tactic.Linarith

/-! A gap of one good per person separates the costs of two reserve
levels. Payments on the smaller level no longer need to be strict. -/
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

variable [Nonempty I] [Finite G]

omit [Nonempty I] in
theorem Level.factor (x : Level u p t X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (y : Feasible Y) (l : Live u Y)
    (f : Nat.card I + t ≤ (Free Y).ncard) :
    total p X * L ≤ total p Y := by
  obtain ⟨Z,z,m,h,r⟩ := boost_reserve (b := t) hu y (S := univ) (by rwa [ncard_univ])
  refine (mul_le_mul_of_nonneg_right (x.best Z z (fun i ↦ (l i).trans_le (m i)) r)
    g.pos.le).trans ?_
  unfold total
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ ↦ g.step (h i (mem_univ i)))

theorem Level.span (x : Level u p r X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (y : Feasible Y)
    (m : ∀ i, u i (X i) ≤ u i (Y i) ∨ Quote u p t i (Y i)) :
    (Free Y).ncard ≤ r ∨ (Free Y).ncard < Nat.card I + t := by
  by_contra! f
  have l : Live u Y := fun i ↦ (m i).elim ((x.live i).trans_le) Quote.live
  have b (i) : p i (Y i) * L ≤ p i (X i) * L + total p Y := by
    rcases m i with d|⟨k,a,W,w,e⟩
    · exact (mul_le_mul_of_nonneg_right (g.weak d) g.pos.le).trans
        (le_add_of_nonneg_right (g.total_pos _).le)
    have h := (mul_le_mul_of_nonneg_right ((g.weak e).trans (g.at_most W i)) g.pos.le).trans
      (w.factor hu g y l (by omega))
    exact h.trans (le_add_of_nonneg_left (mul_pos (g.positive _ _) g.pos).le)
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ b i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at s
  exact (x.jump hu g y l f.1).not_ge s

theorem Shelf.span (h : Shelf u p t F) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p r X) (y : Feasible Y)
    (m : ∀ i, u i (X i) ≤ u i (Y i) ∨ u i (F i) ≤ u i (Y i)) :
    (Free Y).ncard ≤ r ∨ (Free Y).ncard < Nat.card I + t := by
  apply x.span hu g y
  intro i
  rcases m i with a|a
  · exact Or.inl a
  obtain ⟨s,b,W,w,e⟩ := h.quoted i
  exact Or.inr ⟨s,b,W,w,e.trans a⟩

theorem Shelf.exact (h : Shelf u p t F) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p r X) (b : Nat.card I + t ≤ r + 1) :
    ∃ H, Live u H ∧
      (∀ i, u i (H i) = min (u i (X i)) (u i (F i))) ∧
      Domain.L u H univ ∅ ∅ r := by
  classical
  let H (i : I) := if u i (X i) ≤ u i (F i) then X i else F i
  have e (i) : u i (H i) = min (u i (X i)) (u i (F i)) := by
    unfold H
    split
    · exact (min_eq_left (by assumption)).symm
    exact (min_eq_right (by order)).symm
  have m : Meets u H X := fun i ↦ by rw [e]; exact min_le_left _ _
  refine ⟨H,fun i ↦ by rw [e]; exact lt_min (x.live i) (h.live i),e,
    Domain.all_stock.mpr ⟨⟨X,x.feasible,m,x.room⟩,?_⟩⟩
  intro Y y l
  have d (i) := l i
  have s := h.span hu g x y (fun i ↦ min_le_iff.mp (by rw [← e]; exact d i))
  omega

end FairMany.Tariff
