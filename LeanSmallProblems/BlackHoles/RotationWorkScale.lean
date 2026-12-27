module
public import LeanSmallProblems.BlackHoles.RotationWorkSplit

/-! # Dependence on the missing scale

On the active support let p be the squared charge proportions.
At t = 1 / h² = 0 the normalized potentials are all 1. Their slopes
are a common shift minus q² times the projection of each coupling row
onto the mean row. The common part cancels for any finite number of fields.
-/
@[expose] public section
noncomputable section
namespace RotationWorkScale
open Filter Topology
variable {ι : Type*} [Fintype ι]

def fraction (p : ι → ℝ) (f : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  p i * f i t / ∑ j, p j * f j t

theorem slope {p g : ι → ℝ} {f : ι → ℝ → ℝ} {w e : ℝ}
    (hp : ∑ j, p j = 1) (hz : ∀ i, f i 0 = 1)
    (hf : ∀ i, HasDerivAt (f i) (w - e * g i) 0) (i : ι) :
    HasDerivAt (fraction p f i) (p i * e * ((∑ j, p j * g j) - g i)) 0 := by
  have hs : (∑ j, p j * f j 0) = 1 := by simp [hz, hp]
  have ht : (∑ j, p j * (w - e * g j)) = w - e * (∑ j, p j * g j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul,
      mul_left_comm (p _) e, ← Finset.mul_sum]
  have den := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hf j).const_mul (p j))
  have h := ((hf i).const_mul (p i)).div den (by simpa only [hs] using one_ne_zero)
  convert h using 1
  · rfl
  rw [hs, ht, hz]
  ring

theorem changes {p g : ι → ℝ} {f : ι → ℝ → ℝ} {w e : ℝ}
    (hp : ∑ j, p j = 1) (hz : ∀ i, f i 0 = 1)
    (hf : ∀ i, HasDerivAt (f i) (w - e * g i) 0)
    {i : ι} (hi : 0 < p i) (he : 0 < e) (hne : g i ≠ ∑ j, p j * g j) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), fraction p f i t ≠ fraction p f i (t / 4) := by
  let a := p i * e * ((∑ j, p j * g j) - g i)
  have hn : a ≠ 0 := mul_ne_zero (mul_ne_zero hi.ne' he.ne') (sub_ne_zero.mpr hne.symm)
  have hd : HasDerivAt (fraction p f i) a 0 := slope hp hz hf i
  have hs : HasDerivAt (fun t => fraction p f i (t / 4)) (a * (1 / 4)) 0 := by
    have h₀ : HasDerivAt (fraction p f i) a ((0 : ℝ) / 4) := by simpa using hd
    exact h₀.comp 0 ((hasDerivAt_id' (0 : ℝ)).div_const 4)
  have h := (hd.sub hs).eventually_ne (c := 0)
    (show a - a * (1 / 4) ≠ 0 by intro h; apply hn; linarith)
  filter_upwards [h] with t ht
  exact sub_ne_zero.mp ht

end RotationWorkScale
