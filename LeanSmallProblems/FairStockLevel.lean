module

public import LeanSmallProblems.FairStockGauge
import Mathlib.Tactic.Linarith

/-! A single scale supports every reserve level. For strict replacement
payments one may use individual quotes from different minimizers. -/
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


structure Level (u : I → Set G → R) (p : I → Set G → ℝ) (r : ℕ)
    (X : I → Set G) : Prop where
  feasible : Feasible X
  live : Live u X
  room : r ≤ (Free X).ncard
  best : ∀ Y, Feasible Y → Live u Y → r ≤ (Free Y).ncard → total p X ≤ total p Y

lemma Level.compare (x : Level u p r X) (w : Level u p t W) (a : r ≤ t) :
    total p X ≤ total p W :=
  x.best W w.feasible w.live (a.trans w.room)

variable [Nonempty I] [Finite G]

theorem level (hu : ∀ j, StrictMono (u j)) (p : I → Set G → ℝ)
    (n : Nat.card I + r ≤ Nat.card G) :
    ∃ X, Level u p r X := by
  obtain ⟨W,w⟩ := exists_stage hu n
  obtain ⟨X,⟨f,g,q⟩,z⟩ := Set.Finite.exists_minimalFor (total p)
    {X | Feasible X ∧ Live u X ∧ r ≤ (Free X).ncard} (by toFinite_tac)
    ⟨W,w.feasible,w.live,w.left.ge⟩
  exact ⟨X,f,g,q,fun Y y h b ↦ le_of_not_gt fun l ↦ l.not_ge (z (j := Y) ⟨y,h,b⟩ l.le)⟩

theorem Level.jump (x : Level u p r X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (y : Feasible Y) (l : Live u Y) (f : r < (Free Y).ncard) :
    total p X * L + Fintype.card I * total p Y < total p Y * L := by
  by_contra! b
  have t (i : I) : p i (Y i) * (L - 1) ≤ Fintype.card I * total p Y := by
    obtain ⟨Z,z,m,h,v⟩ := boost_reserve (b := r) hu y (S := {i})
      (by rw [ncard_singleton]; omega)
    have a := x.best Z z (fun j ↦ (l j).trans_le (m j)) v
    have e := g.save m i
    have k := g.step (h i rfl)
    linarith [mul_le_mul_of_nonneg_right (a.trans (show total p Z ≤
      total p Y + p i (Z i) - p i (Y i) from le_sub_iff_add_le.mpr e)) g.pos.le]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ t i)
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
  change total p Y * (L - 1) ≤ _ at s
  linarith [mul_lt_mul_of_pos_right g.high (g.total_pos Y)]

theorem Level.stop (x : Level u p r W) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (a : total p X ≤ total p W) (l : Live u X)
    (b : ∀ i, p i (F i) ≤ total p Y) (d : Live u F)
    (y : Feasible Y) (e : Keeps u F X Y) : (Free Y).ncard ≤ r := by
  have v : Live u Y := fun i ↦ (e i).elim (fun h ↦ (l i).trans_le h)
    (fun h ↦ (d i).trans h)
  exact le_of_not_gt fun t ↦ (x.jump hu g y v t).not_ge (g.quote a b e)

theorem Level.stage (x : Level u p r X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) : Stage u r X := by
  have b := x.stop hu g (X := X) (Y := X) le_rfl x.live (g.at_most X) x.live x.feasible
    (fun _ ↦ Or.inl le_rfl)
  refine ⟨x.feasible,b.antisymm x.room,x.live,fun Y y m f i ↦ ?_⟩
  by_contra! a
  exact (x.best Y y (fun j ↦ (x.live j).trans_le (m j)) f).not_gt
    (Finset.sum_lt_sum (fun j _ ↦ g.weak (m j))
      ⟨i,Finset.mem_univ _,g.down a⟩)

end FairMany.Tariff
