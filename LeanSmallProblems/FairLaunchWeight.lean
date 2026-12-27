module

public import LeanSmallProblems.FairLaunchRule

/-! At the budget boundary one cannot rely on an extra unassigned
good. The strict gain of the leading payer survives a reallocation
that keeps just one good with any zero-weight failed owner. -/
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

variable [Finite G]

theorem slot_positive (s : ScaleDown u p) (v : ∀ i A, 0 < p i A)
    (hu : ∀ j, StrictMono (u j)) (z : Roof w) (b : w ∈ CoverSlot u p r W j)
    (x : Feasible X) (m : Meets u W X) (l : u j (W j) < u j (X j))
    (a : r < (X i).ncard) : 0 < w i := by
  by_contra! d
  have c := le_antisymm d (z.1 i).1
  have k := Lead.weight b.2 v z
  have h : j ≠ i := fun e ↦ d.not_gt (e ▸ k)
  obtain ⟨g,e⟩ := (ncard_pos (s := X i) (toFinite _)).mp (by omega)
  obtain ⟨Y,⟨y,f,t⟩,q⟩ := reflow_trim (u := u) (b := r) x
    (singleton_subset_iff.mpr e) (by rw [ncard_singleton]; omega)
  have u' : Live u Y := by
    intro l
    by_cases o : l = i
    · rw [o,q]
      exact hu i (empty_ssubset.mpr (singleton_nonempty _))
    exact ((b.1.live l).trans_le (m l)).trans_le (t l o)
  apply (b.1.best _ y u' f).not_gt
  apply Finset.sum_lt_sum
  · intro l _
    by_cases n : l = i
    · simp [n,c]
    exact mul_le_mul_of_nonneg_left (s.weak _ _ _ ((m _).trans (t _ n))) (z.1 l).1
  exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (s.step _ _ _ (l.trans_le (t j h))) k⟩

omit [Fintype I] in
theorem extension_grants [Finite I] (hu : ∀ j, StrictMono (u j))
    (e : ∀ j : I, (insert j S).ncard ≤ r) :
    ExtensionRule u r (fun W _ X ↦ Improves u W X S) := by
  intro W w _ h j
  let _ : Nonempty I := ⟨j⟩
  obtain ⟨Y,y,f,g,_⟩ := boost w hu (insert j S) ((e j).trans h)
  obtain ⟨X,x,d,o,m⟩ := extend hu y
  exact ⟨X,⟨x,d⟩,o,fun i ↦ (f _).trans (m i),(g j (Or.inl rfl)).trans_le (m j),
    fun i t ↦ (g i (Or.inr t)).trans_le (m i)⟩

end FairMany.Tariff
