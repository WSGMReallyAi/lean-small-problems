module

public import LeanSmallProblems.FairPlateauPlan

/-! One unit of credit cancels every loss on a non-root multi-item
package. Keep both packages of the recipient in the accounting. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

open Swap

def Counted (u : I → Set G → R) (F X W : I → Set G) (D : Set I) (i : I) :=
  Lost u F X W D \ (Big X \ {i})

variable [Finite I] [Finite G]

lemma excess_cut (x : Feasible X) (g : ∀ j, (X j).Nonempty) (s : T ⊆ S) :
    Excess X S = Excess X (S \ T) + Excess X T := by
  have := items_cut x s
  have := ncard_sdiff_add_ncard_of_subset s
  have := excess_eq x g S
  have := excess_eq x g T
  have := excess_eq x g (S \ T)
  omega

lemma excess_at (x : Feasible X) (g : ∀ j, (X j).Nonempty) (d : j ∈ D) :
    Excess X D + 1 = Excess X (D \ {j}) + (X j).ncard := by
  have a := excess_cut x g (singleton_subset_iff.mpr d)
  have b := excess_eq x g {j}
  rw [single_items,ncard_singleton] at b
  omega

lemma excess_large (x : Feasible X) (g : ∀ j, (X j).Nonempty)
    (l : T ⊆ Big X) : T.ncard ≤ Excess X T := by
  classical
  induction T, toFinite T using Set.Finite.induction_on with
  | empty => simp
  | @insert j T d _ ih =>
    have := ih (fun _ a ↦ l (Or.inr a))
    have h := excess_at x g (mem_insert j T)
    rw [insert_sdiff_self_of_notMem d] at h
    have : (X j).ncard ≠ 1 := l (mem_insert j T)
    have := (ncard_pos (by toFinite_tac)).mpr (g j)
    rw [ncard_insert_of_notMem d]
    omega

lemma excess_many (x : Feasible X) (g : ∀ j, (X j).Nonempty)
    (s : T ⊆ D) (l : T ⊆ Big X) : T.ncard ≤ Excess X D := by
  rw [excess_cut x g s]
  exact (excess_large x g l).trans (Nat.le_add_left _ _)

theorem count_credit (w : Feasible W) (x : Feasible X)
    (v : ∀ j, (W j).Nonempty) (f : ∀ j, (X j).Nonempty)
    (a : j ∉ D) (n : j ≠ i) (u : I → Set G → R) (F : I → Set G) :
    (W j).ncard + (X j).ncard + Excess W (Dᶜ \ {j}) + (Lost u F X W D).ncard ≤
      Credit W X {i} {j} D + 2 + (Counted u F X W D i).ncard := by
  have h := excess_at w v (show j ∈ Dᶜ from a)
  have g := excess_at x f (show j ∈ (D ∪ {j}) \ {i} from ⟨Or.inr rfl,n⟩)
  have s : Lost u F X W D ∩ (Big X \ {i}) ⊆ ((D ∪ {j}) \ {i}) \ {j} := by
    rintro l ⟨⟨d,_⟩,_,b⟩
    exact ⟨⟨Or.inl d,b⟩,fun y ↦ a ((show l = j from y) ▸ d)⟩
  have := excess_many x f s (fun _ r ↦ r.2.1)
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Lost u F X W D) (Big X \ {i})
  unfold Credit Counted
  omega

theorem Lock.offsets (p : Lock u F X q) (hu : ∀ j, StrictMono (u j)) (v : Live u F)
    (w : Feasible W) (g : Meets u F W) (l : Scale.Claim u X k j i A)
    (s : Disjoint A (Gate W X i {j})) :
    let D := Path W X i {j}
    Nat.card I + k + (Free W).ncard + (W j).ncard + (X j).ncard + Excess W (Dᶜ \ {j}) ≤
      Nat.card G + 2 + (Counted u F X W D i).ncard ∧
    (Nat.card I + k + (Free W).ncard + (W j).ncard + (X j).ncard + Excess W (Dᶜ \ {j}) =
      Nat.card G + 2 + (Counted u F X W D i).ncard → q ≠ j) := by
  have b : i ∉ ({j} : Set I) := (l.ne hu).symm
  have := count_credit w p.part.1 (Axis.positive v g) (Axis.positive v p.base)
    (disjoint_singleton_right.mp (path_cut (W := W) (X := X) b)) (l.ne hu) u F
  have c := p.cut hu v w g l s
  dsimp
  exact ⟨by omega,fun e ↦ c.2 (by omega)⟩

end FairMany.Plateau
