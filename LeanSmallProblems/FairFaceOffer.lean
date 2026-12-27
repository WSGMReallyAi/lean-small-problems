module

public import LeanSmallProblems.FairFaceMix

/-! Each directed bill is bounded by the available goods on that
side and by the size of the chosen group. No sum over outsiders. -/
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

variable [Fintype I] [Finite G]

theorem Face.give (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i))
    (e : Live u F) (n : i ≠ j) (a : A ⊆ V i i) (g : u j (F j) < u j A)
    (s : Disjoint A (Gate (V j) (V i) i {j})) :
    2 * ((V i i).ncard + (V j j).ncard + (V i j).ncard + Nat.card I) ≤
      2 * (Nat.card G + A.ncard + 2) + (S \ {j}).ncard := by
  have b : i ∉ ({j} : Set I) := n
  have t : Internal (fun _ ↦ A) {j} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  have w := (c.rows.panels j).part.1
  have x := (c.rows.panels i).part.1
  obtain ⟨Y,y⟩ := gate_plan w x b t (by rwa [single_items]) (by rwa [single_items])
  let D := Path (V j) (V i) i {j}
  have h : j ∉ D := disjoint_singleton_right.mp (path_cut b)
  have m := c.mix hu e y (path_cut b)
    (singleton_subset_iff.mpr (Or.inl (path_root (W := V j) (X := V i) (i := i) (T := {j}))))
    (by rintro r (rfl : r = j); exact g)
  rw [single_items,single_items,ncard_singleton,ncard_singleton] at m
  have o := excess_at w (Axis.positive e (c.rows.low j)) (show j ∈ Dᶜ from h)
  have r := excess_at x (Axis.positive e (c.rows.low i)) (show j ∈ (D ∪ {j}) \ {i} from
    ⟨Or.inr rfl,n.symm⟩)
  unfold Credit at m
  unfold D at *
  omega

theorem Face.gate (c : Face u K H S F V v) (e : Live u F) (n : i ≠ j) :
    (Gate (V j) (V i) i {j}).ncard + (V j j).ncard + Nat.card I ≤ Nat.card G + 2 := by
  have w := (c.rows.panels j).part.1
  have x := (c.rows.panels i).part.1
  have p := Axis.positive e (c.rows.low j)
  have b : i ∉ ({j} : Set I) := n
  have := gate_count w x p b
  have := excess_at w p (show j ∈ (Path (V j) (V i) i {j})ᶜ from
    disjoint_singleton_right.mp (path_cut b))
  omega

theorem Face.direction (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i))
    (e : Live u F) (n : i ≠ j) :
    Nat.card I + bill u F V i j + (V j j).ncard ≤
      Nat.card G + 2 + ((S \ {j}).ncard / 2 + 1 - (V i j).ncard) := by
  have m := c.gate e n
  by_contra! b
  have a : bill u F V i j ≤ (V i i).ncard := amount_cap hu _ _ _
  have := ncard_sdiff_add_ncard_of_subset (gate_sub (W := V j) (X := V i) (i := i)
    (T := {j}))
  obtain ⟨A,l,r⟩ := exists_subset_card_eq
    (show (V i i).ncard + 1 - bill u F V i j ≤
      (V i i \ Gate (V j) (V i) i {j}).ncard by omega)
  have z := l.trans sdiff_subset
  have q := demand hu (A := V i i) (B := A) (i := j) (F := F) (by unfold bill at *; omega) z
  have := c.give hu e n z q (disjoint_left.mpr fun _ t ↦ (l t).2)
  omega

theorem Face.pair (c : Face u K H {i,j} F V v) (hu : ∀ i, StrictMono (u i))
    (e : Live u F) (n : i ≠ j) :
    Nat.card I + bill u F V i j + (V j j).ncard ≤ Nat.card G + 2 ∧
    Nat.card I + bill u F V j i + (V i i).ncard ≤ Nat.card G + 2 := by
  have y := c.direction hu e n
  have z := c.direction hu e n.symm
  have := Axis.size_pos e (c.rows.low i) j
  have := Axis.size_pos e (c.rows.low j) i
  rw [show ({i,j} : Set I) \ {j} = {i} by ext; simp; grind,ncard_singleton] at y
  rw [show ({i,j} : Set I) \ {i} = {j} by ext; simp; grind,ncard_singleton] at z
  omega

end FairMany.Tariff
