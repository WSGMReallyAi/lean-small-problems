module

public import LeanSmallProblems.Erdos677.RowFormula

/-!
# 固定起点时插值整除所需的最小通用乘数
-/

@[expose] public section
namespace Erdos677.RowLeast
open Finset Polynomial RowFormula

variable {ι : Type*} {I : Finset ι} {v b D : ι → ℤ} {x N : ℤ}

def mass (I : Finset ι) (v : ι → ℤ) (x : ℤ) := ∏ i ∈ I, (x - v i)

def cost (I : Finset ι) (v D : ι → ℤ) (x : ℤ) := mass I v x / I.lcm D

lemma factor (hd : ∀ i ∈ I, x - v i = b i * D i) :
    I.lcm D * cost I v D x = mass I v x := by
  have hh : I.lcm D ∣ mass I v x := by
    apply Finset.lcm_dvd
    intro i hi
    exact (show D i ∣ x - v i by rw [hd i hi]; exact dvd_mul_left _ _).trans
      (dvd_prod_of_mem (fun j => x - v j) hi)
  exact Int.mul_ediv_cancel' hh

lemma zero_away (hx : ∀ i ∈ I, x ≠ v i) : mass I v x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hx i hi)

theorem transport (hd : ∀ i ∈ I, x - v i = b i * D i) {F : ℤ[X]}
    (hg : ∀ i ∈ I, D i ∣ F.eval (v i)) : mass I v x ∣ cost I v D x * F.eval x := by
  have hh : I.lcm D ∣ F.eval x := by
    apply Finset.lcm_dvd
    intro i hi
    have he := Polynomial.sub_dvd_eval_sub x (v i) F
    rw [hd i hi] at he
    exact (dvd_sub_left (hg i hi)).mp ((dvd_mul_left _ _).trans he)
  rw [← factor hd,mul_comm (cost I v D x)]
  exact mul_dvd_mul_right hh _

/-- 即便只测试常数多项式，通用乘数也必须是此数的倍数。 -/
theorem sharp (hd : ∀ i ∈ I, x - v i = b i * D i) (hx : ∀ i ∈ I, x ≠ v i) :
    (∀ F : ℤ[X], (∀ i ∈ I, D i ∣ F.eval (v i)) → mass I v x ∣ N * F.eval x) ↔
      cost I v D x ∣ N := by
  constructor
  · intro hall
    have he := hall (C (I.lcm D)) (by intro i hi; rw [eval_C]; exact Finset.dvd_lcm hi)
    have hp : I.lcm D ≠ 0 := left_ne_zero_of_mul ((factor hd).trans_ne (zero_away hx))
    rw [eval_C,← factor hd,mul_comm N] at he
    exact (mul_dvd_mul_iff_left hp).mp he
  intro hh F hg
  exact (transport hd hg).trans (mul_dvd_mul_right hh _)

/-- 对常数取插值，证明新乘数总整除导数给出的旧乘数。 -/
theorem compare [DecidableEq ι] (hi : I.Nonempty) (hv : Set.InjOn v I)
    (hx : ∀ i ∈ I, x ≠ v i) (hd : ∀ i ∈ I, x - v i = b i * D i)
    (hn : ∀ i ∈ I, b i * weight I v i ∣ N) : cost I v D x ∣ N := by
  have hp : I.lcm D ≠ 0 := left_ne_zero_of_mul ((factor hd).trans_ne (zero_away hx))
  have hm : (mass I v x : ℚ) ≠ 0 := by exact_mod_cast zero_away hx
  obtain ⟨n,he⟩ := formula (F := C ((I.lcm D : ℤ) : ℚ)) (g := fun _ => I.lcm D)
    hv hx hd hn (fun _ h => Finset.dvd_lcm h) (by simp) (by
      exact degree_C_le.trans_lt (by exact_mod_cast Finset.card_pos.mpr hi))
  rw [eval_C,← show (mass I v x : ℚ) = ∏ i ∈ I, ((x : ℚ) - v i) by
    simp [mass],div_eq_iff hm,← factor hd] at he
  have ht : N * I.lcm D = n * (I.lcm D * cost I v D x) := by exact_mod_cast he
  refine ⟨n,mul_right_cancel₀ hp ?_⟩
  rw [ht]
  ring

end Erdos677.RowLeast
