module

public import LeanSmallProblems.FairFaceBudget

/-! With two active agents the cover cost of everybody else is
measured at the original floor H, fixed independently of the pair. -/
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

lemma Covers.raise (h : Covers u H T A) (r : Meets u H F) : Covers u F T A :=
  fun j t B u' ↦ h j t B ((r j).trans u')

variable [Fintype I] [Finite G]

theorem Face.protect (c : Face u K H S F V v) (hu : ∀ j, StrictMono (u j))
    (d : Covers u H Sᶜ A) (z : i ∈ S) :
    K i + Sᶜ.ncard < A.ncard + amount u F (S \ {i}) (V i i) :=
  (d.raise c.rows.up).bill hu (c.rows.panels i).part.1 (c.rows.low i)
    (c.rows.marked i z) (not_not.mpr z) (fun _ n t ↦ ⟨not_not.mp t,n⟩)

theorem Face.cover_two (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (l : Live u H) (n : i ≠ j) (d : Covers u H {i,j}ᶜ A) :
    2 * Nat.card I + max (K i + (V j j).ncard) (K j + (V i i).ncard)
      ≤ Nat.card G + A.ncard + 3 ∧
    K i + Nat.card I ≤ A.ncard + bill u F V i j + 1 ∧
    K j + Nat.card I ≤ A.ncard + bill u F V j i + 1 := by
  have a := c.protect hu d (mem_insert i {j})
  have b := c.protect hu d (mem_insert_of_mem i (mem_singleton j))
  rw [show ({i,j} : Set I) \ {i} = {j} by ext; simp; grind] at a
  rw [show ({i,j} : Set I) \ {j} = {i} by ext; simp; grind] at b
  have t := ncard_add_ncard_compl ({i,j} : Set I)
  rw [ncard_pair n] at t
  have y := c.pair hu (c.positive l) n
  unfold bill at *
  omega

theorem Face.pair_margin (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (l : Live u H) (n : i ≠ j) (d : Covers u H {i,j}ᶜ A)
    (p : 0 < K i) (q : 0 < K j) (m : Nat.card G ≤ Nat.card I + K i + K j) :
    Nat.card I ≤ A.ncard + 1 ∧
    2 * Nat.card I + max (K i + (V j j).ncard) (K j + (V i i).ncard)
      ≤ Nat.card G + A.ncard + 3 := by
  have h := c.cover_two hu l n d
  have b := c.budget hu (c.positive l) (mem_insert i {j}) (mem_insert_of_mem _ rfl) p q m
  omega

theorem Face.small_rows (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (l : Live u H) (n : i ≠ j) (d : Covers u H {i,j}ᶜ A)
    (a : A.ncard ≤ Nat.card I + r - 2)
    (m : Nat.card G ≤ Nat.card I + K i + K j) :
    (V i i).ncard ≤ K i + r + 1 ∧ (V j j).ncard ≤ K j + r + 1 := by
  have t := ncard_le_card ({i,j} : Set I)
  rw [ncard_pair n] at t
  have := c.cover_two hu l n d
  omega

end FairMany.Tariff
