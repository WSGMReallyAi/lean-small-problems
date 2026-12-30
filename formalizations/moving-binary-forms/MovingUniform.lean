module
public import MovingAsymptotic
public import MovingLocal

/-! Uniform version of the moving-root estimate: the input is a
family of number fields, roots, points and costs with explicit uniform
bounds. This is parameterized by arbitrary families and makes no
unproved assumption about the arithmetic Jacobian. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry
open Filter Finset OAI.NumberTheory.Transcendence.Arith
open Erdos677.OpenAIBridge

theorem uniform_moving_root
    {X A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {F : X → Type} [∀ s, Field (F s)] [∀ s, NumberField (F s)]
    (hdeg : ∃ r, ∀ s, Module.finrank ℚ (F s) ≤ r)
    (beta : ∀ s, A → F s) (x : ∀ s, F s)
    (H E R : X → ℝ) (P : X → Finset Nat.Primes)
    (hH : ∀ s, 0 ≤ H s) (hE : ∀ s, 1 ≤ E s) (hR : ∀ s, 0 ≤ R s)
    (K : ℝ) (hK : 0 ≤ K)
    (hBeta : ∀ s j, height (beta s j) ≤ K * E s)
    (hLow : ∀ s, H s - K * E s ≤ height (x s))
    (hUp : ∀ s, height (x s) ≤ H s + K * E s)
    (hDisc : ∀ s, Real.log |NumberField.discr (F s)| / Module.finrank ℚ (F s) ≤ K * E s)
    (hP : ∀ s, (∑ p ∈ P s, Real.log (p.val : ℝ)) ≤ R s + K * E s)
    (hDistinct : ∀ s, Function.Injective (beta s))
    (hxne : ∀ s j, x s ≠ beta s j)
    (hint : ∀ s j, IsIntegral ℤ (beta s j))
    (hmarked : ∀ s (w : FinPlace (F s)) j,
      w.abv (x s - beta s j) ≠ 1 → w.resPrime ∈ P s)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, ∀ s, (((Fintype.card A - 1 : ℕ) : ℝ) - eta) * H s ≤ R s + C * E s := by
  classical
  let d : ℝ := ((Fintype.card A - 1 : ℕ) : ℝ)
  let c := d - eta
  by_cases hc : 0 < c
  · by_contra hn
    push Not at hn
    choose z hz using fun n : ℕ => hn n
    have hbad : ∀ n, R (z n) + (n : ℝ) * E (z n) < c * H (z n) := hz
    obtain ⟨hT, hsmall⟩ := bad_scale c hc (H ∘ z) (E ∘ z) (R ∘ z)
      (fun n => hE (z n)) (fun n => hR (z n)) hbad
    let u : Ultrafilter ℕ := Ultrafilter.of atTop
    have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have hTu : Tendsto (H ∘ z) u atTop := hT.mono_left hu
    have hsmallu (e : ℝ) (he : 0 < e) : ∀ᶠ i in u, E (z i) ≤ e * H (z i) :=
      (hsmall e he).filter_mono hu
    have hcost (e : ℝ) (he : 0 < e) : ∀ᶠ i in u, K * E (z i) ≤ e * H (z i) := by
      filter_upwards [hsmallu (e/(K+1)) (by positivity)] with i hi
      have h1 := mul_le_mul_of_nonneg_left hi hK
      have h2 : K * (e / (K+1)) ≤ e := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (show 0 < K+1 by linarith)).mpr
        nlinarith
      calc
        K * E (z i) ≤ K * (e / (K+1) * H (z i)) := h1
        _ = (K * (e/(K+1))) * H (z i) := by ring
        _ ≤ e * H (z i) := mul_le_mul_of_nonneg_right h2 (hH (z i))
    have hLarge : ∀ᶠ i in u, (1/2 : ℝ) * H (z i) ≤ height (x (z i)) := by
      filter_upwards [hcost (1/2) (by norm_num)] with i hi
      linarith [hLow (z i)]
    have hUpper : ∃ C : ℝ, ∀ᶠ i in u, height (x (z i)) ≤ C * H (z i) := by
      refine ⟨2, ?_⟩
      filter_upwards [hcost 1 (by norm_num)] with i hi
      linarith [hUp (z i)]
    have hRoot : ∀ j e, 0 < e → ∀ᶠ i in u, height (beta (z i) j) ≤ e * (H ∘ z) i := by
      intro j e he
      filter_upwards [hcost e he] with i hi
      exact (hBeta (z i) j).trans hi
    obtain ⟨r, hr⟩ := hdeg
    letI : ∀ i : ℕ, Field ((F ∘ z) i) := fun i => inferInstanceAs (Field (F (z i)))
    letI : ∀ i : ℕ, NumberField ((F ∘ z) i) := fun i => inferInstanceAs (NumberField (F (z i)))
    have hmain := moving_root_asymptotic (u := u) (F := F ∘ z)
      ⟨r, fun i => hr (z i)⟩ hTu (fun i => beta (z i)) (fun i => x (z i))
      hRoot (alpha := 1/2) (by norm_num) hLarge hUpper
      (Eventually.of_forall fun i => hDistinct (z i))
      (Eventually.of_forall fun i => hxne (z i))
      (Eventually.of_forall fun i => hint (z i))
      (P ∘ z) (Eventually.of_forall fun i => hmarked (z i))
      (eps := eta/2) (by positivity)
    have hC : ∀ᶠ i : ℕ in u, ((d+2)*K) ≤ (i : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop ((d+2)*K))).filter_mono hu
    have hfinal : ∀ᶠ i : ℕ in u, False := by
      filter_upwards [hmain,hC] with i hi hci
      change d * height (x (z i)) ≤ _ + _ + (eta/2) * H (z i) at hi
      have hd : 0 ≤ d := by unfold d; positivity
      have hlow := mul_le_mul_of_nonneg_left (hLow (z i)) hd
      have hce := mul_le_mul_of_nonneg_right hci (show 0 ≤ E (z i) by linarith [hE (z i)])
      have hp := hP (z i)
      have hdis := hDisc (z i)
      have hpos := mul_nonneg heta.le (hH (z i))
      simp only [Function.comp_apply] at hi
      have hf := hbad i
      dsimp only [c] at hf
      nlinarith
    exact (Filter.Eventually.exists hfinal).elim fun _ h => h
  · refine ⟨0,fun s => ?_⟩
    have hcn : c ≤ 0 := le_of_not_gt hc
    have hm := mul_nonpos_of_nonpos_of_nonneg hcn (hH s)
    change c * H s ≤ R s + 0 * E s
    simpa using hm.trans (hR s)

#print axioms uniform_moving_root
end OAI.NumberTheory.Vojta.Geometry
