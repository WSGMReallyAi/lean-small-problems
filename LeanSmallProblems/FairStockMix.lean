module

public import LeanSmallProblems.FairStockPay

/-! An extra unit is lost when switching across unequal levels, even
if the two utility profiles are incomparable. -/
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

theorem Shelf.loss (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p t X) (y : Feasible Y) (m : Meets u F Y) :
    (Free Y).ncard ≤ max (t+1) r - 1 + (Strong u F X \ Strong u F Y).ncard := by
  refine (x.loss hu g y h.quoted m).trans (Nat.add_le_add_left (ncard_le_ncard ?_) _)
  intro l e
  exact ⟨(m l).trans_lt e.1,fun b ↦ (show u l (F l) < u l (Y l) from b).ne e.2.symm⟩

theorem Shelf.both (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p t X) (w : Level u p r W) (a : t < r)
    (y : Plan W X Q T D Y) (d : Disjoint D T) (z : ∀ l ∈ T, u l (F l) < u l (Q l)) :
    2 * (Free Y).ncard + 1 ≤ 2 * r + (Changes u F X W \ T).ncard := by
  have m : Meets u F Y := by
    intro i
    by_cases e : i ∈ T
    · rw [y.2.1 i e]; exact (z i e).le
    by_cases f : i ∈ D
    · rw [y.2.2.1 i f]; exact h.base w le_rfl i
    rw [y.2.2.2 _ (fun b ↦ b.elim f e)]
    exact h.base x a.le i
  have b := h.loss hu g x y.1 m
  have c := h.loss hu g w y.1 m
  rw [lost_eq y z] at b
  rw [lost_eq (reverse_plan y) z] at c
  have l : Disjoint (Lost u F X W D) (Lost u F W X (D ∪ T)ᶜ) :=
    disjoint_left.mpr fun _ e f ↦ f.1 (Or.inl e.1)
  have e := ncard_le_ncard (changes_sub (u := u) (X := X) (W := W) (F := F) d)
  rw [ncard_union_eq l] at e
  omega

theorem Shelf.credit (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p t X) (w : Level u p r W) (a : t < r)
    (y : Plan W X Q T D Y) (d : Disjoint D T) (s : S ⊆ D ∪ T)
    (z : ∀ l ∈ T, u l (F l) < u l (Q l)) :
    2 * ((Items X S).ncard + Nat.card I + T.ncard + Credit W X S T D) + 1 ≤
      2 * (Nat.card G + S.ncard + (Items Q T).ncard) + (Changes u F X W \ T).ncard := by
  have b := h.both hu g x w a y d z
  have m := y.reserve w.feasible x.feasible (w.stage hu g).nonempty (x.stage hu g).nonempty d s
  rw [(w.stage hu g).left] at m
  omega

end FairMany.Tariff
