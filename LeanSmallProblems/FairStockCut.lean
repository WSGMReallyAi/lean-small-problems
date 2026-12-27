module

public import LeanSmallProblems.FairStockPair

/-! A lower bound for the amount of stock in a reachable group.
An actual dissatisfied observer is removed from both loss sets. -/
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
variable [Finite G]

section
variable [Finite I]

lemma stock_add (w : Feasible W) (n : ∀ j, (W j).Nonempty) (D : Set I) :
    Nat.card I + (Free W).ncard + Excess W D + Excess W Dᶜ = Nat.card G := by
  have := Domain.stock_count w D
  have := ncard_add_ncard_compl D
  have := excess_eq w n D
  have := excess_eq w n Dᶜ
  omega

lemma stock_mono (w : Feasible W) (n : ∀ j, (W j).Nonempty) (b : D ⊆ E) :
    Excess W D ≤ Excess W E := by
  have := items_cut w b
  have := excess_eq w n E
  have := excess_eq w n D
  have := excess_eq w n (E \ D)
  have := ncard_sdiff_add_ncard_of_subset b
  omega

theorem stock_block (z : Blocked u W X k i) (hu : ∀ j, StrictMono (u j))
    (w : Feasible W) (x : Feasible X) (n : ∀ j, (W j).Nonempty)
    (m : Fails u X k (X i)) :
    k + Loss W X {i} (Path W X i ∅) +
      (Gate W X i ∅ \ Traced u W X k i).ncard ≤ Excess W (Path W X i ∅) := by
  have := z.threshold hu w x n m
  unfold Drag at this
  have := stock_add w n (Path W X i ∅)
  omega

theorem stock_cut (w : Feasible W) (x : Feasible X)
    (n : ∀ j, (W j).Nonempty) (l : ∀ j, (X j).Nonempty)
    (y : Plan W X (fun _ ↦ A) {q} D Y) (d : Disjoint D {q}) (o : i ∈ D)
    (m : Scale.Claim u X k q i A) :
    (Free Y).ncard + Excess W D = k + Excess X ((D ∪ {q}) \ {i}) + (Free X).ncard := by
  have := stock_add w n D
  have a := y.reserve w x n l d (singleton_subset_iff.mpr (Or.inl o : i ∈ D ∪ {q}))
  rw [single_items,single_items,ncard_singleton,ncard_singleton,Credit] at a
  have := m.count
  omega

end

variable [Fintype I] [Nonempty I]

theorem Coherent.cut (c : Coherent u p) (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    (x : Level u p 0 X) (w : Level u p r W)
    (m : Scale.Claim u X k q i A) (z : Disjoint A (Gate W X i {q})) :
    let D := Path W X i {q}
    ∃ Y, Plan W X (fun _ ↦ A) {q} D Y ∧
      (Free Y).ncard + Excess W D = k + Excess X ((D ∪ {q}) \ {i}) ∧
      (r < (Free Y).ncard → ∀ s F, r ≤ s → s ≤ (Free Y).ncard → Shelf u p s F →
        (Free Y).ncard ≤ (Lost u F X W D).ncard ∧
        (Free Y).ncard ≤ r + (Lost u F W X (D ∪ {q})ᶜ).ncard ∧
        2 * (Free Y).ncard ≤ r + (Changes u F X W \ {q}).ncard) := by
  have n : i ∉ ({q} : Set I) := (m.ne hu).symm
  have t : Internal (fun _ ↦ A) {q} :=
    fun _ _ _ f e _ _ ↦ (mem_singleton_iff.mp f).trans (mem_singleton_iff.mp e).symm
  obtain ⟨Y,y⟩ := gate_plan w.feasible x.feasible n t
    (by rw [single_items]; exact m.sub) (by rwa [single_items])
  have b := stock_cut w.feasible x.feasible (w.stage hu g).nonempty
    (x.stage hu g).nonempty y (path_cut n) path_root m
  rw [(x.stage hu g).left,add_zero] at b
  have l : Live u Y := by
    intro j
    by_cases a : j = q
    · subst j; rw [y.2.1 q rfl]; exact (x.live q).trans m.want
    by_cases e : j ∈ Path W X i {q}
    · rw [y.2.2.1 j e]; exact w.live _
    rw [y.2.2.2 j (fun v ↦ v.elim e a)]
    exact x.live _
  obtain ⟨v,h⟩ := c.law hu y.1 l
  refine ⟨Y,y,b,fun a s F j f e ↦ ?_⟩
  simpa only [zero_add] using h.plan e x w (Nat.zero_lt_of_lt a) a (Nat.zero_le _) j f
    y (path_cut n) (by rintro _ (rfl : _ = q); exact (e.base x (Nat.zero_le _) _).trans_lt m.want)

end FairMany.Tariff
