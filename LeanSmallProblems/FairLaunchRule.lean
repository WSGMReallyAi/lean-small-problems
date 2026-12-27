module

public import LeanSmallProblems.FairStockFinal

/-! Select a reserve allocation first and apply a prescribed extension
rule before looking for a failed owner. The extension has to improve
a designated person, who will be chosen using the partial prices. -/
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

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

def ExtensionRule (u : I → Set G → R) (r : ℕ)
    (P₀ : (I → Set G) → I → (I → Set G) → Prop) :=
  ∀ W, Feasible W → Live u W → r ≤ (Free W).ncard → ∀ j,
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u W X ∧
      u j (W j) < u j (X j) ∧ P₀ W j X

def Lead (p : I → Set G → ℝ) (W : I → Set G) (j : I) :=
  ∀ i, p i (W i) ≤ p j (W j)

def CoverSlot (u : I → Set G → R) (p : I → Set G → ℝ) (r : ℕ)
    (W : I → Set G) (j : I) :=
  {w : I → ℝ | Level u (fun i A ↦ w i * p i A) r W ∧
    Lead (fun i A ↦ w i * p i A) W j}

lemma slot_closed (u : I → Set G → R) (p : I → Set G → ℝ)
    (r : ℕ) (W : I → Set G) (j : I) : IsClosed (CoverSlot u p r W j) := by
  by_cases h : Feasible W ∧ Live u W ∧ r ≤ (Free W).ncard
  · have e : CoverSlot u p r W j =
        {w : I → ℝ | (∀ Y, Feasible Y → Live u Y → r ≤ (Free Y).ncard →
          score p w W ≤ score p w Y) ∧ ∀ i, w i * p i (W i) ≤ w j * p j (W j)} := by
      ext w
      exact ⟨fun z ↦ ⟨z.1.best,z.2⟩,
        fun z ↦ ⟨⟨h.1,h.2.1,h.2.2,z.1⟩,z.2⟩⟩
    rw [e,ofPred_and]
    refine IsClosed.inter (every_closed fun Y ↦ ?_) (every_closed fun i ↦ ?_)
    · apply when_closed
      apply when_closed
      apply when_closed
      exact isClosed_le (continuous_score p W) (continuous_score p Y)
    exact isClosed_le ((continuous_apply i).mul continuous_const)
      ((continuous_apply j).mul continuous_const)
  have e : CoverSlot u p r W j = ∅ := eq_empty_of_forall_notMem fun _ z ↦
    h ⟨z.1.feasible,z.1.live,z.1.room⟩
  rw [e]
  exact isClosed_empty

omit [Fintype I] in
lemma lead_exists [Finite I] [Nonempty I] (p : I → Set G → ℝ) (W : I → Set G) :
    ∃ j, Lead p W j := by
  obtain ⟨j,_,e⟩ := Set.Finite.exists_maximalFor (fun i ↦ p i (W i)) univ
    (toFinite _) univ_nonempty
  exact ⟨j,fun i ↦ le_of_not_gt fun t ↦ t.not_ge (e (mem_univ i) t.le)⟩

lemma Lead.weight (a : Lead (fun i A ↦ w i * p i A) W j)
    (v : ∀ i A, 0 < p i A) (z : Roof w) : 0 < w j := by
  obtain ⟨i,b⟩ := Roof_positive z
  have l := (mul_pos b (v i (W i))).trans_le (a i)
  exact pos_of_mul_pos_left l (v _ _).le

end FairMany.Tariff
