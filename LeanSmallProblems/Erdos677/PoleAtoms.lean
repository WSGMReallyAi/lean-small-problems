module

public import Mathlib

/-!
# 饱和交数的有限生成与乘法检验

输入是在可比向量之间可以取差的非负整数向量族。
-/

@[expose] public section
namespace Erdos677.PoleAtoms

variable {ι : Type*} [Finite ι] {S : (ι → ℕ) → Prop}

def atoms (S : (ι → ℕ) → Prop) : Set (ι → ℕ) :=
  {x | Minimal (fun y => S y ∧ y ≠ 0) x}

theorem finite (S : (ι → ℕ) → Prop) : (atoms S).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  exact hne (le_antisymm hle (hy.2 hx.1 hle))

omit [Finite ι] in
lemma reduce {x y : ι → ℕ} (hy : y ≠ 0) (hle : y ≤ x) : x - y < x := by
  refine lt_of_le_of_ne (fun i => Nat.sub_le _ _) (fun he => ?_)
  apply hy
  funext i
  have h₁ := congrFun he i
  have h₂ := hle i
  simp only [Pi.sub_apply,Pi.zero_apply] at *
  omega

/-- 先取有限多个不可再减的向量，再以严格递降分解每个输入。 -/
theorem generate (hd : ∀ x y, S x → S y → y ≤ x → S (x - y))
    (x : ι → ℕ) (hx : S x) :
    ∃ l : List (ι → ℕ), l.sum = x ∧ ∀ y ∈ l, y ∈ atoms S := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hz : x = 0
    · exact ⟨[],by simp [hz],by simp⟩
    obtain ⟨y,hle,hy⟩ := exists_minimal_le_of_wellFoundedLT
      (fun y => S y ∧ y ≠ 0) x ⟨hx,hz⟩
    obtain ⟨l,hl,ha⟩ := ih (x - y) (reduce hy.1.2 hle) (hd x y hx hy.1.1 hle)
    refine ⟨y :: l,?_,?_⟩
    · rw [List.sum_cons,hl,add_tsub_cancel_of_le hle]
    simp only [List.mem_cons]
    rintro w (rfl|hw)
    · exact hy
    exact ha w hw

theorem test (hd : ∀ x y, S x → S y → y ≤ x → S (x - y))
    (P : (ι → ℕ) → Prop) (h₀ : P 0)
    (hp : ∀ x y, P x → P y → P (x + y)) :
    (∀ x, S x → P x) ↔ ∀ x ∈ atoms S, P x := by
  refine ⟨fun h x hx => h x hx.1.1,fun h x hx => ?_⟩
  obtain ⟨l,rfl,ha⟩ := generate hd x hx
  clear hx
  induction l with
  | nil => exact h₀
  | cons y l ih =>
    rw [List.sum_cons]
    exact hp _ _ (h y (ha y (by simp))) (ih fun z hz => ha z (by simp [hz]))

end Erdos677.PoleAtoms
