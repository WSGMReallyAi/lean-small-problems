module

public import LeanSmallProblems.FairStockSwitch
import Mathlib.Tactic.Linarith

/-! Simultaneous ordinal floors for all feasible reserve levels.
Representatives need not be disjoint. Every quoted optimum on an
earlier level pays all coordinates of the common floor at once. -/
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


structure Shelf (u : I → Set G → R) (p : I → Set G → ℝ) (r : ℕ) (F : I → Set G) :
    Prop where
  quoted : ∀ i, Quote u p r i (F i)
  least : ∀ ⦃i A⦄, Quote u p r i A → u i (F i) ≤ u i A

lemma Shelf.live (h : Shelf u p r F) : Live u F := fun i ↦ (h.quoted i).live

lemma Shelf.base (h : Shelf u p r F) (x : Level u p t X) (n : t ≤ r) :
    Meets u F X := fun _ ↦ h.least ⟨t,n,X,x,le_rfl⟩

lemma Shelf.decreasing (h : Shelf u p r F) (f : Shelf u p t H) (a : t ≤ r) :
    Meets u F H := by
  intro i
  obtain ⟨s,n,X,x,g⟩ := f.quoted i
  exact h.least ⟨s,n.trans a,X,x,g⟩

variable [Nonempty I] [Finite G]

theorem shelf (hu : ∀ j, StrictMono (u j)) (p : I → Set G → ℝ)
    (n : Nat.card I ≤ Nat.card G) (r : ℕ) :
    ∃ F, Shelf u p r F := by
  obtain ⟨X,x⟩ := level hu p (r := 0) (by omega)
  have y (i) : ∃ A, Quote u p r i A ∧ ∀ B, Quote u p r i B → u i A ≤ u i B := by
    obtain ⟨A,a,f⟩ := Set.Finite.exists_minimalFor (u i)
      {B | Quote u p r i B} (by toFinite_tac)
      ⟨X i,0,Nat.zero_le _,X,x,le_rfl⟩
    exact ⟨A,a,fun _ b ↦ le_of_not_gt fun t ↦ t.not_ge (f b t.le)⟩
  choose F h l using y
  exact ⟨F,h,fun i A ↦ l i A⟩

theorem Shelf.cap (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p t X) (a : t < r) (y : Feasible Y)
    (e : Keeps u F X Y) : (Free Y).ncard < r := by
  by_contra! f
  have k (i) : u i (X i) ≤ u i (Y i) ∨
      ∃ A, Quote u p r i A ∧ u i A < u i (Y i) :=
    (e i).imp id (fun b ↦ ⟨F i,h.quoted i,b⟩)
  have := x.strict hu g y f k
  omega

theorem Shelf.restore (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p t X) (a : t < r)
    (y : Reflow u X i r Y) :
    u i (Y i) ≤ u i (F i) ∧ (r < (Free Y).ncard → u i (Y i) < u i (F i)) := by
  have l : u i (Y i) ≤ u i (F i) := by
    by_contra! b
    apply (h.cap hu g x a y.1 _).not_ge y.2.1
    intro j
    by_cases d : j = i
    · exact Or.inr (d.symm ▸ b)
    exact Or.inl (y.2.2 j d)
  refine ⟨l,fun d ↦ ?_⟩
  obtain ⟨Z,z,m,f,b⟩ := boost_reserve (b := r) hu y.1 (S := {i})
    (by rw [ncard_singleton]; omega)
  by_contra! o
  apply (h.cap hu g x a z _).not_ge b
  intro j
  by_cases e : j = i
  · subst j
    exact Or.inr (o.trans_lt (f i rfl))
  exact Or.inl ((y.2.2 j e).trans (m j))

end FairMany.Tariff
