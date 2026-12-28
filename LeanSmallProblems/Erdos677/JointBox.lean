module

public import LeanSmallProblems.Erdos677.CutRatio

/-!
# 从有界整数关系到任意多列的联合秩

只要求各行读数落在整数区间里。坐标集可以无限，列数有限。
先在行空间中取基，再计数。没有用到区间问题的额外假设。
-/

@[expose] public section
namespace Erdos677.JointBox
open Finset Module Submodule

variable {α ι : Type*} [Fintype ι] {L C : ℕ} {A : α → ι → ℤ}

def read (a z : ι → ℤ) : ℤ := ∑ j, z j * a j

def short (A : α → ι → ℤ) (L : ℕ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, (z i).natAbs ≤ L) → (∀ p, read (A p) z = 0) → z = 0

def row (A : α → ι → ℤ) (p : α) : ι → ℚ := fun i ↦ A p i

noncomputable def dimension (A : α → ι → ℤ) :=
  finrank ℚ (span ℚ (Set.range (row A)))

theorem transfer {z : ι → ℤ} (hz : ∀ p, read (A p) z = 0)
    {v : ι → ℚ} (hv : v ∈ span ℚ (Set.range (row A))) :
    ∑ i, (z i : ℚ) * v i = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    simpa [read, row] using congrArg (Int.cast : ℤ → ℚ) (hz p)
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add, sum_add_distrib, hx, hy]
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (↑(z _)) a]
    rw [← Finset.mul_sum, hx, mul_zero]

theorem faithful (h : span ℚ (Set.range (row A)) = ⊤)
    {z : ι → ℤ} (hz : ∀ p, read (A p) z = 0) : z = 0 := by
  classical
  funext j
  have hv := transfer hz (v := fun i ↦ if i = j then 1 else 0) (by rw [h]; trivial)
  simpa using hv

theorem bound (a z : ι → ℤ) (hz : ∀ i, (z i).natAbs ≤ L) :
    |read a z| ≤ (L : ℤ) * (∑ i, (a i).natAbs : ℕ) := by
  rw [read]
  push_cast
  rw [Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by have := hz i; rw [abs_le]; omega) (abs_nonneg _)

def entry (x : ι → Fin (L + 1)) (i : ι) : ℤ := (x i).val

/-- 任意足够的读数集上的乘积上界。 -/
theorem capacity {β : Type*} [Fintype β] {a : β → ι → ℤ}
    (h : short a L) :
    (L + 1) ^ Fintype.card ι ≤ ∏ p, (2 * (L * ∑ i, (a p i).natAbs) + 1) := by
  classical
  let D (p : β) := L * ∑ i, (a p i).natAbs
  let ev (x : ι → Fin (L + 1)) (p : β) : Fin (2 * D p + 1) :=
    ⟨(read (a p) (entry x) + (D p : ℤ)).toNat, by
      have hb := bound (L := L) (a p) (entry x) (fun i ↦ by
        simpa [entry] using Nat.le_of_lt_succ (x i).isLt)
      rw [← Nat.cast_mul, abs_le] at hb
      change -(D p : ℤ) ≤ _ ∧ _ ≤ (D p : ℤ) at hb
      omega⟩
  have hin : Function.Injective ev := by
    intro x y he
    have hz : (fun i ↦ entry x i - entry y i) = 0 := by
      apply h
      · intro i
        have := (x i).isLt
        have := (y i).isLt
        unfold entry
        omega
      intro p
      have hxy := congrArg Fin.val (congrFun he p)
      have ha (w : ι → Fin (L + 1)) : 0 ≤ read (a p) (entry w) + (D p : ℤ) := by
        have hb := bound (L := L) (a p) (entry w) (fun i ↦ by
          simpa [entry] using Nat.le_of_lt_succ (w i).isLt)
        rw [← Nat.cast_mul, abs_le] at hb
        exact neg_le_iff_add_nonneg.mp hb.1
      change (read (a p) (entry x) + (D p : ℤ)).toNat =
        (read (a p) (entry y) + (D p : ℤ)).toNat at hxy
      have h₁ := ha x
      have h₂ := ha y
      have h₃ : read (a p) (entry x) = read (a p) (entry y) := by omega
      simpa [read, sub_mul, sum_sub_distrib] using sub_eq_zero.mpr h₃
    funext i
    apply Fin.ext
    simpa [entry, sub_eq_zero] using congrFun hz i
  simpa [D, Fintype.card_fun, Fintype.card_pi] using Fintype.card_le_of_injective _ hin

/-- 只按行空间的维数计入读数。 -/
theorem rank_bound (h : short A L) (hc : ∀ p, ∑ i, (A p i).natAbs ≤ C) :
    (L + 1) ^ Fintype.card ι ≤ (2 * (L * C) + 1) ^ dimension A := by
  classical
  obtain ⟨β,b,_,hs,hi⟩ := exists_linearIndependent' ℚ (row A)
  let := hi.finite
  let := Fintype.ofFinite β
  have hd : dimension A = Fintype.card β := by
    rw [dimension, ← hs, finrank_span_eq_card hi]
  have h' : short (A ∘ b) L := by
    intro z hz he
    apply h z hz
    intro p
    have hv : row A p ∈ span ℚ (Set.range (row (A ∘ b))) := by
      change row A p ∈ span ℚ (Set.range (row A ∘ b))
      rw [hs]
      exact subset_span (Set.mem_range_self _)
    have hw := transfer he hv
    unfold row at hw
    unfold read
    exact_mod_cast hw
  refine (capacity h').trans ?_
  rw [hd, ← card_univ, ← prod_const]
  apply Finset.prod_le_prod
  intro p _
  have := hc (b p)
  unfold Function.comp
  gcongr

/-- 只要所有少一维的投影容量都不够，就能排除任意大小的整数关系。 -/
theorem full (h : short A L) (hc : ∀ p, ∑ i, (A p i).natAbs ≤ C)
    (hl : (2 * (L * C) + 1) ^ (Fintype.card ι - 1) < (L + 1) ^ Fintype.card ι) :
    span ℚ (Set.range (row A)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [Module.finrank_pi]
  change Fintype.card ι ≤ dimension A
  by_contra! hh
  exact hl.not_ge ((rank_bound h hc).trans (Nat.pow_le_pow_right (by omega) (by omega)))

end Erdos677.JointBox
