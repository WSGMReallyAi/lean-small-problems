module

public import LeanSmallProblems.FairTariffFamily
public import LeanSmallProblems.FairFlowFill

/-! Exchange the two proposed packages of each agent independently.
The proposals need not individually be feasible before the exchange. -/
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

open Classical in
noncomputable def flip (X W : I → Set G) (D : Set I) (i : I) :=
  if i ∈ D then W i else X i

def Fits (X W : I → Set G) (D : Set I) :=
  Feasible (flip X W D) ∧ Feasible (flip W X D)

lemma flip_in (h : i ∈ D) : flip X W D i = W i := by simp [flip,h]
lemma flip_off (h : i ∉ D) : flip X W D i = X i := by simp [flip,h]

lemma flip_meet (d : Meets u F X) (g : Meets u F W) (D : Set I) :
    Meets u F (flip X W D) := by
  intro i
  by_cases h : i ∈ D
  · rw [flip_in h]
    exact g _
  rw [flip_off h]
  exact d _

lemma flip_sum {L : Type*} [AddCommMonoid L] (f : I → Set G → L)
    (X W : I → Set G) (D : Set I) (i : I) :
    f i (flip X W D i) + f i (flip W X D i) = f i (X i) + f i (W i) := by
  by_cases h : i ∈ D
  · rw [flip_in h,flip_in h,add_comm]
  rw [flip_off h,flip_off h]

variable [Fintype I] [Finite G]

lemma sum_full (x : Feasible X) (l : Free X = ∅) : ∑ i, (X i).ncard = Nat.card G := by
  apply Partitioned.sum_sizes
  refine ⟨x,fun z ↦ ?_⟩
  by_contra! f
  exact notMem_empty _ (l ▸ (show z ∈ Free X from f))

theorem Price.flip_total (c : Price u F v) (hu : ∀ j, StrictMono (u j))
    (x : mass u F v X = 1) (w : mass u F v W = 1)
    (b : Meets u F U) (g : Meets u F Q) (y : Fits U Q D)
    (d : ∀ i, charge u F v i (U i) + charge u F v i (Q i) ≤
      charge u F v i (X i) + charge u F v i (W i)) :
    (∑ i, (U i).ncard) + (∑ i, (Q i).ncard) = Nat.card G + Nat.card G := by
  obtain ⟨a,e,_⟩ := c.two hu x w y.1 y.2 (flip_meet b g D) (flip_meet g b D)
    (fun i ↦ (flip_sum (charge u F v) _ _ _ i).le.trans (d i))
  have p := congrArg₂ (· + ·) (sum_full y.1 a) (sum_full y.2 e)
  rw [← Finset.sum_add_distrib] at p ⊢
  exact (Finset.sum_congr rfl fun i _ ↦ (flip_sum (fun _ A ↦ A.ncard) U Q D i).symm).trans p

end FairMany.Tariff
