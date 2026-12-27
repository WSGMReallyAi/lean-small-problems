module

public import LeanSmallProblems.FairStockCut

/-! All failed owners must reach enough extra goods, or lose enough
strict comparisons to the same reference row. The reference can be
chosen at any feasible reserve level, including zero. -/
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

theorem Coherent.reach (c : Coherent u p) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p 0 X) (w : Level u p r W) (e : Shelf u p r F)
    (m : Fails u X k (X i)) :
    let D := Path W X i ∅
    k ≤ Excess W D + max r (Lost u F X W D).ncard ∧
    2 * k ≤ 2 * Excess W D + r +
      max r (min (Nat.card I - 1) (Changes u F X W).ncard) := by
  have j := (w.stage hu g).nonempty
  by_cases b : Blocked u W X k i
  · have := stock_block b hu w.feasible x.feasible j m
    dsimp only
    omega
  unfold Blocked at b
  push Not at b
  obtain ⟨q,A,h,o⟩ := b
  obtain ⟨Y,_,v,z⟩ := c.cut hu g x w h (Set.disjoint_iff_inter_eq_empty.mpr o)
  have n : i ∉ ({q} : Set I) := (h.ne hu).symm
  have a : Path W X i {q} ⊆ Path W X i ∅ :=
    fun _ s ↦ (force_mono (empty_subset _) (disjoint_singleton_left.mpr n) s).1
  have := stock_mono w.feasible j a
  dsimp only
  by_cases f : r < (Free Y).ncard
  · obtain ⟨d,_,l⟩ := z f r F le_rfl f.le e
    have := ncard_le_ncard (show Lost u F X W (Path W X i {q}) ⊆
        Lost u F X W (Path W X i ∅) from fun _ h ↦ ⟨a h.1,h.2⟩)
    have := ncard_le_ncard (show Changes u F X W \ {q} ⊆ Changes u F X W from sdiff_subset)
    have t := ncard_le_ncard (show Changes u F X W \ {q} ⊆ ({q} : Set I)ᶜ from
      fun _ h ↦ h.2)
    rw [ncard_compl,ncard_singleton] at t
    omega
  omega

theorem Coherent.hold (c : Coherent u p) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p 0 X) (w : Level u p r W) (m : Fails u X k (X i))
    (a : r < k) (b : Nat.card I + r ≤ 2 * k) :
    ∃ j ∈ Path W X i ∅, 1 < (W j).ncard := by
  have l := stock_add w.feasible (w.stage hu g).nonempty ∅
  obtain ⟨F,e⟩ := shelf hu p (by omega) r
  have d := (c.reach hu g x w e m).2
  by_contra! z
  have y := (w.stage hu g).nonempty
  have t : Excess W (Path W X i ∅) = 0 := (excess_zero w.feasible y).mpr fun j v ↦
    le_antisymm (z j v) ((ncard_pos (toFinite _)).mpr (y j))
  omega

end FairMany.Tariff
