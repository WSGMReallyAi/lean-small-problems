module

public import Mathlib

/-!
# 不要求各行互素的插值清分母公式
-/

@[expose] public section
namespace Erdos677.RowFormula
open Finset Polynomial

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {v b D : ι → ℤ} {x N : ℤ}

def weight (I : Finset ι) (v : ι → ℤ) (i : ι) := ∏ j ∈ I.erase i, (v i - v j)

lemma nonzero (hv : Set.InjOn v I) {i : ι} (hi : i ∈ I) : weight I v i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr fun he => (mem_erase.mp hj).1 (hv (mem_erase.mp hj).2 hi he.symm)

lemma term {a w b d g : ℤ} (ha : a ≠ 0) (hw : w ≠ 0) (hd : a = b * d)
    (hn : b * w ∣ N) (hg : d ∣ g) :
    ∃ n : ℤ, (N : ℚ) * ((w : ℚ)⁻¹ * (a : ℚ)⁻¹ * g) = n := by
  obtain ⟨s,hs⟩ := hn
  obtain ⟨t,ht⟩ := hg
  refine ⟨s * t,?_⟩
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  field_simp
  rw [hs,ht,hd]
  push_cast
  ring

/-- 节点可取任意互异整数。给定每行的值及其整除性后，其他变量已不必出现。 -/
theorem formula {F : ℚ[X]} {g : ι → ℤ} (hv : Set.InjOn v I)
    (hx : ∀ i ∈ I, x ≠ v i) (hd : ∀ i ∈ I, x - v i = b i * D i)
    (hn : ∀ i ∈ I, b i * weight I v i ∣ N) (hg : ∀ i ∈ I, D i ∣ g i)
    (hf : ∀ i ∈ I, F.eval (v i : ℚ) = g i) (hdeg : F.degree < I.card) :
    ∃ n : ℤ, (N : ℚ) * F.eval (x : ℚ) / (∏ i ∈ I, ((x : ℚ) - v i)) = n := by
  let u : ι → ℚ := fun i => v i
  have hu : Set.InjOn u I := by
    intro i hi j hj he
    exact hv hi hj (by unfold u at he; exact_mod_cast he)
  have ha : ∀ i ∈ I, (x : ℚ) ≠ u i := by
    intro i hi
    unfold u
    exact_mod_cast hx i hi
  have he := Lagrange.eq_interpolate_of_eval_eq (fun i => (g i : ℚ)) hu hdeg hf
  have hp : (∏ i ∈ I, ((x : ℚ) - u i)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr (ha i hi))
  have hi (i) (h : i ∈ I) :
      ∃ n : ℤ, (N : ℚ) * (Lagrange.nodalWeight I u i * ((x : ℚ) - u i)⁻¹ * g i) = n := by
    have hw : Lagrange.nodalWeight I u i = ((weight I v i : ℤ) : ℚ)⁻¹ := by
      simp only [weight, Int.cast_prod, Int.cast_sub, Lagrange.nodalWeight, prod_inv_distrib,u]
    rw [hw,show (x : ℚ) - u i = ((x - v i : ℤ) : ℚ) by simp [u]]
    exact term (sub_ne_zero.mpr (hx i h)) (nonzero hv h) (hd i h) (hn i h) (hg i h)
  choose! n hn' using hi
  refine ⟨∑ i ∈ I, n i,?_⟩
  change (N : ℚ) * F.eval (x : ℚ) / (∏ i ∈ I, ((x : ℚ) - u i)) = _
  rw [he,Lagrange.eval_interpolate_not_at_node _ ha,Lagrange.eval_nodal,
    mul_left_comm,mul_div_cancel_left₀ _ hp,mul_sum,Int.cast_sum]
  exact sum_congr rfl hn'

end Erdos677.RowFormula
