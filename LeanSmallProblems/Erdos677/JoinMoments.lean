module

public import LeanSmallProblems.Erdos677.SpectrumJoin

/-!
# 用有限个混合矩判定两组标签是否同时出现

a q、b q 分别为 q 在两边出现的次数。对共同出现的标签要求次数至多 r。
单侧出现的标签允许任意重数。两组系统可以使用不同的标签集。
-/

@[expose] public section
namespace Erdos677.JoinMoments
open Finset

variable {α β : Type*} {s : Finset α} {t : Finset β}
  {a b : α → ℕ} {c d : β → ℕ} {j r : ℕ}

def bounded (s : Finset α) (a b : α → ℕ) (r : ℕ) :=
  ∀ q ∈ s, a q ≠ 0 → b q ≠ 0 → a q ≤ r ∧ b q ≤ r

def agrees (s : Finset α) (a b : α → ℕ) :=
  ∀ q ∈ s, a q = 0 ↔ b q = 0

def eval (s : Finset α) (a b : α → ℕ) (f : ℕ → ℤ) :=
  ∑ q ∈ s, ((a q : ℤ) * f (b q) + (b q : ℤ) * f (a q))

def moment (s : Finset α) (a b : α → ℕ) (j : ℕ) :=
  eval s a b fun n => (n : ℤ) ^ j

def missed (s : Finset α) (a b : α → ℕ) :=
  eval s a b fun n => if n = 0 then 1 else 0

def poly (r n : ℕ) : ℤ := ∏ i ∈ range r, ((i : ℤ) + 1 - n)

def test (s : Finset α) (a b : α → ℕ) (r j : ℕ) :=
  eval s a b fun n => (n : ℤ)^j * poly r n

theorem zero (r : ℕ) : poly r 0 = r.factorial := by
  induction r with
  | zero => simp [poly]
  | succ r ih =>
    unfold poly at *
    rw [prod_range_succ,ih,Nat.factorial_succ]
    push_cast
    ring

theorem root {n : ℕ} (hn : n ≠ 0) (hr : n ≤ r) : poly r n = 0 := by
  unfold poly
  apply prod_eq_zero_iff.mpr
  exact ⟨n-1,mem_range.mpr (by omega),by omega⟩

theorem next (s : Finset α) (a b : α → ℕ) (r j : ℕ) :
    test s a b (r+1) j = ((r : ℤ)+1) * test s a b r j - test s a b r (j+1) := by
  unfold test eval poly
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  simp only [prod_range_succ,pow_succ]
  ring

theorem determine (h : ∀ i ≤ j + r, moment s a b i = moment t c d i) :
    test s a b r j = test t c d r j := by
  induction r generalizing j with
  | zero => simpa [moment,test,poly] using h j (by omega)
  | succ r ih =>
    rw [next,next,ih (j := j) (fun i hi => h i (by omega)),
      ih (j := j+1) (fun i hi => h i (by omega))]

theorem evaluate (h : bounded s a b r) :
    test s a b r 0 = (r.factorial : ℤ) * missed s a b := by
  unfold test missed eval
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  by_cases ha : a q = 0
  · simp [ha,zero,mul_comm]
  by_cases hb : b q = 0
  · simp [hb,zero,mul_comm]
  obtain ⟨hl,hr⟩ := h q hq ha hb
  simp [ha,hb,root ha hl,root hb hr]

theorem recover (ha : bounded s a b r) (hb : bounded t c d r)
    (h : ∀ i ≤ r, moment s a b i = moment t c d i) :
    missed s a b = missed t c d := by
  have he := determine (j := 0) (r := r) (by simpa using h :
    ∀ i ≤ 0+r, moment s a b i = moment t c d i)
  rw [evaluate ha,evaluate hb] at he
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.factorial_pos r).ne' :
    (r.factorial : ℤ) ≠ 0) he

theorem missing_iff : missed s a b = 0 ↔ agrees s a b := by
  unfold missed eval agrees
  rw [sum_eq_zero_iff_of_nonneg]
  · apply forall_congr'
    intro q
    apply forall_congr'
    intro _
    by_cases ha : a q = 0 <;> by_cases hb : b q = 0 <;> simp [ha,hb]
  · intro q _
    dsimp
    split_ifs <;> positivity

theorem sufficient (ha : bounded s a b r) (hb : bounded t c d r)
    (h : ∀ i ≤ r, moment s a b i = moment t c d i) :
    agrees s a b ↔ agrees t c d := by
  rw [← missing_iff,← missing_iff,recover ha hb h]

theorem first_order (h : bounded s a b 1) :
    missed s a b = moment s a b 0 - moment s a b 1 := by
  have h₀ (l : ℕ) : test s a b 0 l = moment s a b l := by simp [test,poly,moment]
  have he := evaluate h
  rw [next,h₀,h₀] at he
  simpa using he.symm

end Erdos677.JoinMoments
