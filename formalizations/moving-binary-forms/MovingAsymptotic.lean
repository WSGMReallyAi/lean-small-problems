module

public import MovingSequence
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Absorb all finite small-root height terms into an arbitrary epsilon
of the scale. The resulting inequality is the precise asymptotic moving
root estimate needed for the uniform polynomial-height argument. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry

open Filter Finset OAI.NumberTheory.Transcendence.Arith

theorem eventually_small_sum {ι J : Type} [Fintype J] {u : Ultrafilter ι}
    {H : ι → ℝ} (hH : Tendsto H u atTop) (g : ι → J → ℝ)
    (hg : ∀ j eps, 0 < eps → ∀ᶠ i in u, g i j ≤ eps * H i)
    {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ i in u, ∑ j, g i j ≤ eps * H i := by
  classical
  let delta := eps / ((Fintype.card J : ℝ) + 1)
  have hd : 0 < delta := by unfold delta; positivity
  have hh : ∀ᶠ i in u, ∀ j, g i j ≤ delta * H i :=
    eventually_all.mpr fun j => hg j delta hd
  have hratio : (Fintype.card J : ℝ) * delta ≤ eps := by
    unfold delta
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < (Fintype.card J : ℝ)+1 by positivity)).mpr
    nlinarith
  filter_upwards [hh,hH.eventually (eventually_ge_atTop (0 : ℝ))] with i hi hHi
  calc
    _ ≤ ∑ j : J, delta * H i := Finset.sum_le_sum fun j _ => hi j
    _ = (Fintype.card J : ℝ) * (delta * H i) := by simp
    _ = ((Fintype.card J : ℝ) * delta) * H i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hHi

theorem eventually_small_diff {ι A : Type} {u : Ultrafilter ι}
    {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {H : ι → ℝ} (hH : Tendsto H u atTop) (beta : ∀ i, A → F i)
    (hβ : ∀ j eps, 0 < eps → ∀ᶠ i in u, height (beta i j) ≤ eps * H i)
    (j l : A) {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ i in u, height (beta i l - beta i j) ≤ eps * H i := by
  filter_upwards [hβ l (eps/3) (by positivity), hβ j (eps/3) (by positivity),
    hH.eventually (eventually_ge_atTop (Real.log 2 / (eps/3)))] with i hl hj hHi
  have hlog : Real.log 2 ≤ eps/3 * H i := by
    have h := (div_le_iff₀ (show 0 < eps/3 by positivity)).mp hHi
    simpa only [mul_comm] using h
  rw [sub_eq_add_neg]
  have hadd := height_add_le (beta i l) (-(beta i j))
  rw [height_neg] at hadd
  linarith

theorem moving_root_asymptotic
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (hdeg : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (hH : Tendsto H u atTop)
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (beta : ∀ i, A → F i) (x : ∀ i, F i)
    (hBeta : ∀ j eps, 0 < eps → ∀ᶠ i in u, height (beta i j) ≤ eps * H i)
    {alpha : ℝ} (ha : 0 < alpha)
    (hLarge : ∀ᶠ i in u, alpha * H i ≤ height (x i))
    (hUpper : ∃ C, ∀ᶠ i in u, height (x i) ≤ C * H i)
    (hDistinct : ∀ᶠ i in u, Function.Injective (beta i))
    (hxne : ∀ᶠ i in u, ∀ j, x i ≠ beta i j)
    (hint : ∀ᶠ i in u, ∀ j, IsIntegral ℤ (beta i j))
    (P : ι → Finset Nat.Primes)
    (hmarked : ∀ᶠ i in u, ∀ (w : FinPlace (F i)) j,
      w.abv (x i-beta i j) ≠ 1 → w.resPrime ∈ P i)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ i in u,
      ((Fintype.card A - 1 : ℕ) : ℝ) * height (x i) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) +
      (∑ p ∈ P i, Real.log (p.val : ℝ)) + eps * H i := by
  obtain ⟨n,idx,hmain⟩ := moving_arithmetic_from_sequences hdeg hH beta x
    hBeta ha hLarge hUpper hDistinct hxne hint P hmarked (eps := eps/2) (by positivity)
  have h1 : ∀ᶠ i in u, ∑ j, height (beta i (idx j)) ≤ eps/8 * H i :=
    eventually_small_sum hH (fun i j => height (beta i (idx j)))
      (fun j e he => hBeta (idx j) e he) (by positivity)
  have h2 : ∀ᶠ i in u, 2 * ((Fintype.card A - 1 : ℕ) : ℝ) * Real.log 2 ≤ eps/8 * H i := by
    let c : ℝ := 2 * ((Fintype.card A - 1 : ℕ) : ℝ) * Real.log 2
    filter_upwards [hH.eventually (eventually_ge_atTop (c / (eps/8)))] with i hi
    have h := (div_le_iff₀ (show 0 < eps/8 by positivity)).mp hi
    simpa only [c,mul_comm] using h
  have h3 : ∀ᶠ i in u, ∑ j, height (beta i j) ≤ eps/8 * H i :=
    eventually_small_sum hH (fun i j => height (beta i j)) hBeta (by positivity)
  have h4 : ∀ᶠ i in u, ∑ j, ∑ l, height (beta i l-beta i j) ≤ eps/8 * H i := by
    refine eventually_small_sum hH (fun i j => ∑ l, height (beta i l-beta i j)) ?_ (by positivity)
    intro j e he
    exact eventually_small_sum hH (fun i l => height (beta i l-beta i j))
      (fun l e he => eventually_small_diff hH beta hBeta j l he) he
  filter_upwards [hmain,h1,h2,h3,h4] with i hm h1i h2i h3i h4i
  linarith

#print axioms eventually_small_sum
#print axioms eventually_small_diff
#print axioms moving_root_asymptotic

end OAI.NumberTheory.Vojta.Geometry
