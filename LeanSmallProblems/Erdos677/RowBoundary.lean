module

public import LeanSmallProblems.Erdos677.RowRounding

/-!
# 舍入门槛可以取等

两端 28、30 的最小公倍数与 20、21 相同。把第二行的一部分质量
移到正中间的 29，给出全部覆盖水平的等号。
-/

@[expose] public section
noncomputable section
namespace Erdos677.RowBoundary
open Finset RowRounding

def S : Finset ℕ := {28,29,30}

def law (a : ℝ) (i d : ℕ) : ℝ :=
  if i = 1 then (if d = 28 then 1 else 0) else
    (if d = 29 then 1 - a else 0) + (if d = 30 then a else 0)

lemma rows : Icc 1 2 = ({1,2} : Finset ℕ) := by
  ext i
  simp only [mem_Icc, mem_insert, mem_singleton]
  omega

lemma eval (a : ℝ) (F : ℕ → ℕ → ℝ) :
    total 2 S (law a) F = F 1 28 + ((1 - a) * F 2 29 + a * F 2 30) := by
  simp [total,rows,S,law]

lemma peak (p : ℕ) :
    p ^ (lcmInterval 19 2).factorization p ∣ 28 ∨
    p ^ (lcmInterval 19 2).factorization p ∣ 30 := by
  have he : lcmInterval 19 2 = Nat.lcm 28 30 := by rw [lcmInterval_two]; decide
  rw [he, Nat.factorization_lcm (by decide) (by decide), Finsupp.sup_apply]
  rcases le_total ((28 : ℕ).factorization p) ((30 : ℕ).factorization p) with h|h
  · rw [sup_eq_right.mpr h]
    exact Or.inr (Nat.ordProj_dvd _ _)
  · rw [sup_eq_left.mpr h]
    exact Or.inl (Nat.ordProj_dvd _ _)

lemma feasible {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    Allowed 2 (lcmInterval 19 2) S (law a) a := by
  have he : lcmInterval 19 2 = 420 := by rw [lcmInterval_two]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i _ d _
    unfold law
    split_ifs <;> linarith
  · intro i _
    by_cases h : i = 1 <;> simp [S,law,h]
  · intro i _
    by_cases h : i = 1 <;> norm_num [S,he,law,h,bad]
    linarith
  intro p _ _
  rw [eval]
  let q := p ^ (lcmInterval 19 2).factorization p
  have hv (d : ℕ) : 0 ≤ hit q d := by unfold hit; split <;> norm_num
  have hp := mul_nonneg (sub_nonneg.mpr hb) (hv 29)
  change a ≤ hit q 28 + ((1 - a) * hit q 29 + a * hit q 30)
  rcases peak p with h|h
  · have hi : hit q 28 = 1 := ite_eq_left h
    linarith only [hi,hp,hb,mul_nonneg ha (hv 30)]
  · have hi : hit q 30 = 1 := ite_eq_left h
    rw [hi,mul_one]
    linarith only [hp,hv 28]

theorem boundary {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    ∃ u : ℝ, (↑(19 + 2 : ℕ) : ℝ) ≤ u ∧
      Allowed 2 (lcmInterval 19 2) S (law a) a ∧
      2 * energy 2 S (law a) u = a * (2 - a) ∧
      ∀ y, 19 + 2 ≤ y → lcmInterval y 2 ≠ lcmInterval 19 2 := by
  refine ⟨27 + a / 2,?_,feasible ha hb,?_,fun y hy => erdos_677_k_two y 19 hy⟩
  · norm_num
    linarith
  rw [energy,eval]
  push_cast
  ring

end Erdos677.RowBoundary
