module

public import LeanSmallProblems.FairLaunchLock
import Mathlib.Tactic.Linarith

/-! All partial predecessors are optimal for a common steep gauge.
The full rows are actual Pareto optima following those predecessors.
Only the indicated reserve and extension rule are fixed in advance. -/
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

variable [Nonempty I] [Finite G]

theorem launch (hu : ∀ j, StrictMono (u j)) (n : Nat.card I + r ≤ Nat.card G)
    (a : ∀ i, r ≤ K i) (b : ExtensionRule u r P₀)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ p L F, Gauge u p L ∧ Shelf u p r F ∧
      ∀ i, ∃ W X j, Launch u p K P₀ r W X j i := by
  obtain ⟨L,h⟩ := exists_gt ((Fintype.card I : ℝ) * Fintype.card I + 1)
  have t : 1 < L := lt_of_le_of_lt (by
    have := mul_self_nonneg (Fintype.card I : ℝ)
    linarith) h
  obtain ⟨w,V₀,V₁,j₀,v,_,d⟩ := launch_common (power_down u t)
    (fun i A ↦ power_pos t i A) hu n a b bad
  let p (i : I) (A : Set G) := w i * power u L i A
  have g : Gauge u p L := by
    refine ⟨fun i A ↦ mul_pos (v i) (power_pos t i A),
      fun {i A B} n ↦ mul_le_mul_of_nonneg_left ((power_down u t).weak i _ _ n) (v i).le,
      ?_,h⟩
    intro i A B e
    unfold p
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (power_step t e) (v i).le
  obtain ⟨F,e⟩ := shelf hu p (by omega) r
  exact ⟨p,L,F,g,e,fun i ↦ ⟨V₀ i,V₁ i,j₀ i,(d i).1,(d i).2.1,(d i).2.2⟩⟩

theorem launch_group (hu : ∀ j, StrictMono (u j)) (n : Nat.card I + r ≤ Nat.card G)
    (a : ∀ i, r ≤ K i) (s : ∀ j, (insert j S).ncard ≤ r)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ p L F, Gauge u p L ∧ Shelf u p r F ∧
      ∀ i, ∃ W X j, Launch u p K (fun W _ X ↦ Improves u W X S) r W X j i :=
  launch hu n a (extension_grants hu s) bad

theorem launch_strict (hu : ∀ j, StrictMono (u j)) (n : Nat.card I + r ≤ Nat.card G)
    (a : ∀ i, r ≤ K i) (s : Nat.card I ≤ r)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ p L F, Gauge u p L ∧ Shelf u p r F ∧
      ∀ i, ∃ W X j, Launch u p K (fun W _ X ↦ Improves u W X univ) r W X j i :=
  launch_group hu n a (fun _ ↦ by simpa only [insert_eq_of_mem (mem_univ _),
    ncard_univ] using s) bad

end FairMany.Tariff
