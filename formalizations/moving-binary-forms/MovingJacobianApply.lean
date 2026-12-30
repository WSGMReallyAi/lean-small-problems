module

public import JacobianStandalone
public import MovingCombine

/-! Apply the actual, unconditional OpenAI bounded-degree Jacobian
estimate to the moving-root log charts and deduce an eventual
arithmetic inequality in the varying fields. The hypotheses describe
the finite-generated coefficient field, chart basis and integral roots;
no surrogate for the Jacobian theorem is assumed. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith

variable {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, F i}

theorem IsEval.eventually_sub (he : IsEval u eval) (x y : K) :
    ∀ᶠ i in u, eval (x-y) i = eval x i - eval y i := by
  filter_upwards [he.add (x-y) y] with i hi
  rw [sub_add_cancel] at hi
  exact eq_sub_of_add_eq hi.symm

theorem IsEval.eventually_nonzero (he : IsEval u eval) {x : K} (hx : x ≠ 0) :
    ∀ᶠ i in u, eval x i ≠ 0 := by
  filter_upwards [he.mul x x⁻¹, he.one] with i hi h1
  rw [mul_inv_cancel₀ hx, h1] at hi
  intro hz
  rw [hz, zero_mul] at hi
  exact one_ne_zero hi

theorem IsEval.eventually_inv (he : IsEval u eval) {x : K} (hx : x ≠ 0) :
    ∀ᶠ i in u, eval x⁻¹ i = (eval x i)⁻¹ := by
  filter_upwards [he.mul x x⁻¹, he.one] with i hi h1
  rw [mul_inv_cancel₀ hx, h1] at hi
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hi.symm)

theorem eventually_moving_arithmetic
    [CharZero K] [Algebra.EssFiniteType ℚ K] [∀ i, NumberField (F i)]
    (he : IsEval u eval) (hdeg : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (hH : Tendsto H u atTop)
    (hh : ∀ x : K, ∃ C, ∀ᶠ i in u, height (eval x i) ≤ C * H i)
    {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    (beta : A → K) (x : K) (hdist : Function.Injective beta) (hx : ∀ j, x ≠ beta j)
    (b : B → K) (hb : ∀ j, b j ≠ 0)
    (basis : Basis (B ⊕ Unit) K Ω[K⁄ℚ])
    (hJac : ∀ j, (x-beta j)⁻¹ =
      basis.det (fun k => dlog ℚ (Sum.elim b (fun _ : Unit => x-beta j) k)))
    {eps : ℝ} (heps : 0 < eps) (P : ι → Finset Nat.Primes)
    (hint : ∀ᶠ i in u, ∀ j, IsIntegral ℤ (eval (b j) i))
    (hmarked : ∀ᶠ i in u, ∀ (w : FinPlace (F i)) j,
      w.abv (eval x i - eval (beta j) i) ≠ 1 → w.resPrime ∈ P i) :
    ∀ᶠ i in u,
      ((Fintype.card A - 1 : ℕ) : ℝ) * height (eval x i) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) + eps * H i +
      (∑ p ∈ P i, Real.log (p.val : ℝ)) + (∑ j, height (eval (b j) i)) +
      2 * ((Fintype.card A - 1 : ℕ) : ℝ) * Real.log 2 +
      (∑ j, height (eval (beta j) i)) +
      ∑ j, ∑ l, height (eval (beta l) i - eval (beta j) i) := by
  classical
  let f (j : A) : B ⊕ Unit → K := Sum.elim b (fun _ : Unit => x-beta j)
  let J (j : A) := (x-beta j)⁻¹
  have hf : ∀ j k, f j k ≠ 0 := by
    intro j k
    cases k with
    | inl l => exact hb l
    | inr l => exact sub_ne_zero.mpr (hx j)
  have hJ0 : ∀ j, J j ≠ 0 := fun j => inv_ne_zero (sub_ne_zero.mpr (hx j))
  have hJactual :=
    erdos677_boundedDegreeJacobianBound he hdeg hH hh basis f hf J hJac hJ0 heps
  have hs : ∀ᶠ i in u, ∀ j, eval (x-beta j) i = eval x i - eval (beta j) i :=
    eventually_all.mpr fun j => he.eventually_sub x (beta j)
  have hiJ : ∀ᶠ i in u, ∀ j, eval (J j) i = (eval (x-beta j) i)⁻¹ :=
    eventually_all.mpr fun j => he.eventually_inv (sub_ne_zero.mpr (hx j))
  have hb0 : ∀ᶠ i in u, ∀ j, eval (b j) i ≠ 0 :=
    eventually_all.mpr fun j => he.eventually_nonzero (hb j)
  have hx0 : ∀ᶠ i in u, ∀ j, eval x i ≠ eval (beta j) i := by
    have ht0 : ∀ᶠ i in u, ∀ j, eval (x-beta j) i ≠ 0 :=
      eventually_all.mpr fun j => he.eventually_nonzero (sub_ne_zero.mpr (hx j))
    filter_upwards [ht0,hs] with i hi his
    intro j h
    exact hi j (by rw [his j,h,sub_self])
  have hd0 : ∀ᶠ i in u, Function.Injective (fun j => eval (beta j) i) := by
    have hp : ∀ᶠ i in u, ∀ j l : A, j ≠ l → eval (beta j) i ≠ eval (beta l) i := by
      apply eventually_all.mpr
      intro j
      apply eventually_all.mpr
      intro l
      by_cases h : j = l
      · exact Eventually.of_forall fun i hn => False.elim (hn h)
      · have hn : beta j - beta l ≠ 0 := sub_ne_zero.mpr (hdist.ne h)
        filter_upwards [he.eventually_nonzero hn, he.eventually_sub (beta j) (beta l)] with i hi his
        intro _ hh
        exact hi (by rw [his,hh,sub_self])
    filter_upwards [hp] with i hi j l hh
    by_contra h
    exact hi j l h hh
  filter_upwards [hJactual,hs,hiJ,hb0,hx0,hd0,hint,hmarked]
    with i hiJactual his hiJi hib0 hix0 hid0 hiint himarked
  obtain ⟨sel,hsel⟩ := exists_nearest_root (fun j => eval (beta j) i) (eval x i)
  have hfval (j : A) :
      (fun k => eval (f j k) i) =
      Sum.elim (fun l => eval (b l) i) (fun _ : Unit => eval x i - eval (beta j) i) := by
    funext k
    cases k
    · rfl
    · exact his j
  have hJval (j : A) :
      eval (J j) i = (eval x i - eval (beta j) i)⁻¹ := by
    rw [hiJi j,his j]
  have hJpoint :
      (∑ᶠ v : Place (F i), v.weight *
        (Real.log (v.abv ((eval x i - eval (beta (sel v)) i)⁻¹)) -
          penalty v (Sum.elim (fun j => eval (b j) i)
             (fun _ : Unit => eval x i - eval (beta (sel v)) i)))) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) + eps * H i := by
    simpa only [hfval,hJval] using hiJactual sel
  exact moving_arithmetic_deduction (fun j => eval (beta j) i) (eval x i) hid0 hix0
    (fun j => eval (b j) i) hiint hib0 (P i) sel hsel
    (fun w h => himarked w (sel (Place.fin w)) h) _ hJpoint

#print axioms IsEval.eventually_sub
#print axioms IsEval.eventually_nonzero
#print axioms IsEval.eventually_inv
#print axioms eventually_moving_arithmetic

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
