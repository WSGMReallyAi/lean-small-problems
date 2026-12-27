module

public import LeanSmallProblems.FairStockDemand

/-! A common partial assignment constrains every failure in every
supported full row. No coordinatewise comparison between the two
assignments is required. -/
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

theorem Shelf.gate (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p 0 X) (w : Level u p r W) (a : 0 < r)
    (m : Scale.Claim u X k q i A) (b : Disjoint A (Gate W X i {q})) :
    2 * (Nat.card I + k + Credit W X {i} {q} (Path W X i {q})) + 1 ≤
        2 * Nat.card G + (Changes u F X W \ {q}).ncard ∧
    (Nat.card I ≤ r + 1 → Nat.card I + k +
        Credit W X {i} {q} (Path W X i {q}) ≤ Nat.card G) := by
  have n : i ∉ ({q} : Set I) := (m.ne hu).symm
  have t : Internal (fun _ ↦ A) {q} :=
    fun _ _ _ f e _ _ ↦ (mem_singleton_iff.mp f).trans (mem_singleton_iff.mp e).symm
  obtain ⟨Y,y⟩ := gate_plan w.feasible x.feasible n t
    (by rw [single_items]; exact m.sub) (by rwa [single_items])
  have l := h.both hu g x w a y (path_cut n)
    (by rintro j (rfl : j = q); exact (h.base x a.le _).trans_lt m.want)
  have d := y.reserve w.feasible x.feasible (w.stage hu g).nonempty (x.stage hu g).nonempty
    (path_cut n) (singleton_subset_iff.mpr (Or.inl (path_root (W := W) (X := X)
      (i := i) (T := {q}))))
  rw [single_items,single_items,ncard_singleton,ncard_singleton,(w.stage hu g).left] at d
  have := m.count
  refine ⟨by omega,fun c ↦ ?_⟩
  have o (j) : u j (W j) ≤ u j (Y j) ∨ Quote u p 0 j (Y j) := by
    by_cases e : j ∈ Path W X i {q}
    · rw [y.2.2.1 _ e]; exact Or.inl le_rfl
    refine Or.inr ⟨0,le_rfl,X,x,?_⟩
    by_cases f : j = q
    · subst j; rw [y.2.1 q rfl]; exact m.want.le
    rw [y.2.2.2 j (fun s ↦ s.elim e f)]
  have := w.span hu g y.1 o
  omega

theorem Shelf.unblocked (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p 0 X) (w : Level u p r W) (a : 0 < r)
    (m : Fails u X k (X i)) (f : Nat.card G < Nat.card I + k + r) :
    ∃ q A, Scale.Claim u X k q i A ∧ Disjoint A (Gate W X i {q}) ∧
      2 * (Nat.card I + k + Credit W X {i} {q} (Path W X i {q})) + 1 ≤
        2 * Nat.card G + (Changes u F X W \ {q}).ncard ∧
      (Nat.card I ≤ r + 1 → Nat.card I + k +
        Credit W X {i} {q} (Path W X i {q}) ≤ Nat.card G) := by
  have o : ¬ Blocked u W X k i := by
    intro b
    have := b.threshold hu w.feasible x.feasible (w.stage hu g).nonempty m
    rw [(w.stage hu g).left] at this
    omega
  unfold Blocked at o
  push Not at o
  obtain ⟨q,A,e,b⟩ := o
  have d := Set.disjoint_iff_inter_eq_empty.mpr b
  exact ⟨q,A,e,d,h.gate hu g x w a e d⟩

end FairMany.Tariff
