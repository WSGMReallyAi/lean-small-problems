module

public import LeanSmallProblems.Erdos677.AnchorContent

/-!
# 在整系数环上同时取所有投影

X 表示方向，外层变量 Y 表示投影坐标。不同格点对应不同的一次因子。
不要求两个一次因子生成单位理想。
-/

@[expose] public section
namespace Erdos677.AnchorProjection
open Polynomial Finset AnchorContent
open scoped Polynomial.Bivariate
variable {S : Finset (ℕ × ℕ)} {r : ℕ × ℕ → ℕ} {R : ℤ[X][Y]}

noncomputable def root (z : ℕ × ℕ) : ℤ[X] := -line z.1 z.2

theorem injective : Function.Injective root := by
  intro u v h
  have he : line u.1 u.2 = line v.1 v.2 := neg_injective h
  apply Prod.ext
  · simpa [line] using congrArg (fun f : ℤ[X] ↦ f.coeff 0) he
  · simpa [line] using congrArg (fun f : ℤ[X] ↦ f.coeff 1) he

noncomputable def part (z : ℕ × ℕ) : ℤ[X][Y] := X - C (root z)

theorem separate {z w : ℕ × ℕ} (hne : z ≠ w) : IsRelPrime (part z) (part w) := by
  apply (prime_X_sub_C (root z)).irreducible.isRelPrime_iff_not_dvd.mpr
  intro h
  apply hne
  apply injective
  have hh := (dvd_iff_isRoot.mp h)
  simpa [IsRoot,part,sub_eq_zero] using hh

noncomputable def block (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℕ) : ℤ[X][Y] :=
  ∏ z ∈ S, part z ^ r z

theorem collect (hr : ∀ z ∈ S, part z ^ r z ∣ R) : block S r ∣ R :=
  prod_dvd_of_isRelPrime (fun _ _ _ _ h ↦ (separate h).pow) hr

theorem degree (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℕ) :
    (block S r).natDegree = ∑ z ∈ S, r z := by
  rw [block, natDegree_prod_of_monic S (fun z ↦ part z ^ r z)
      (fun z _ ↦ (monic_X_sub_C (root z)).pow _)]
  simp only [part, natDegree_pow, natDegree_X_sub_C, mul_one]

theorem residual (hr : ∀ z ∈ S, part z ^ r z ∣ R) (hn : R ≠ 0) :
    ∃ E : ℤ[X][Y], R = E * block S r ∧ E ≠ 0 ∧
      E.natDegree + (∑ z ∈ S, r z) = R.natDegree := by
  obtain ⟨E,hE⟩ := collect hr
  rw [mul_comm] at hE
  have hg : E * block S r ≠ 0 := hE ▸ hn
  obtain ⟨he,hb⟩ := mul_ne_zero_iff.mp hg
  exact ⟨E,hE,he,by rw [hE,natDegree_mul he hb,degree]⟩

theorem saturated (hr : ∀ z ∈ S, part z ^ r z ∣ R) (hn : R ≠ 0)
    (hd : R.natDegree ≤ ∑ z ∈ S, r z) :
    R.natDegree = ∑ z ∈ S, r z ∧ R = C R.leadingCoeff * block S r := by
  obtain ⟨E,he,_,hd'⟩ := residual hr hn
  have hm : (block S r).Monic :=
    monic_prod_of_monic _ _ (fun z _ ↦ (monic_X_sub_C (root z)).pow _)
  have hz : E.natDegree = 0 := by omega
  refine ⟨by omega,?_⟩
  rw [he,leadingCoeff_mul, hm.leadingCoeff,mul_one,leadingCoeff,hz]
  exact congrArg (· * block S r) (eq_C_of_natDegree_eq_zero hz)

theorem project (m n : ℕ) (z : ℕ × ℕ) :
    (part z).eval (line m n) = line (m + z.1) (n + z.2) := by
  simp only [part,root,line,eval_sub,eval_X,eval_C,Nat.cast_add,map_add]
  ring

theorem specialize (m n : ℕ) (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℕ) :
    (block S r).eval (line m n) =
      ∏ z ∈ S, line (m + z.1) (n + z.2) ^ r z := by
  simp only [block,eval_prod,eval_pow,project]

end Erdos677.AnchorProjection
