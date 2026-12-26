module
public import LeanSmallProblems.CHSH.DetectorMask

/-! # Finite probability laws and conditional sampling for a common marginal -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

/-- Expectation notation, used below on finite sample spaces.
No countable additivity or asymptotic compactness arguments are used. -/
structure Prob (Ω : Type*) where
  E : (Ω → ℝ) → ℝ
  const (c : ℝ) : E (fun _ => c) = c
  add (f g : Ω → ℝ) : E (fun x => f x + g x) = E f + E g
  scale (c : ℝ) (f : Ω → ℝ) : E (fun x => c * f x) = c * E f
  pos (f : Ω → ℝ) : (∀ x, 0 ≤ f x) → 0 ≤ E f

namespace Prob

variable {Ω Γ I : Type*}

def pure (x : Ω) : Prob Ω where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  pos _ h := h x

def bind (μ : Prob Ω) (g : Ω → Prob Γ) : Prob Γ where
  E f := μ.E fun x => (g x).E f
  const c := by simp only [const]
  add u v := by simp only [add]
  scale c f := by simp only [scale]
  pos _ h := μ.pos _ fun x => (g x).pos _ h

def map (μ : Prob Ω) (g : Ω → Γ) : Prob Γ where
  E f := μ.E fun x => f (g x)
  const c := μ.const c
  add _ _ := μ.add _ _
  scale c _ := μ.scale c _
  pos _ h := μ.pos _ fun x => h (g x)

def ofWeights [Fintype Ω] (w : Ω → ℝ) (h : ∀ x, 0 ≤ w x) (e : ∑ x, w x = 1) :
    Prob Ω where
  E f := ∑ x, w x * f x
  const c := by rw [← sum_mul, e, one_mul]
  add f g := by simp only [mul_add, sum_add_distrib]
  scale c f := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  pos f hf := sum_nonneg fun i _ => mul_nonneg (h i) (hf i)

theorem linear_sum (μ : Prob Ω) (s : Finset I) (f : I → Ω → ℝ) :
    μ.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i t hi ih => simp only [sum_insert hi, add, ih]

theorem mono (μ : Prob Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : μ.E f ≤ μ.E g := by
  have e : (fun x => f x + (g x - f x)) = g := by ext; ring
  have t := μ.add f (fun x => g x - f x)
  rw [e] at t
  linarith [μ.pos (fun x => g x - f x) (fun x => sub_nonneg.mpr (h x))]

theorem congr (μ : Prob Ω) {f g : Ω → ℝ} (h : ∀ x, f x = g x) : μ.E f = μ.E g :=
  congrArg μ.E (funext h)

open scoped Classical in
def mass (μ : Prob Ω) (x : Ω) : ℝ := μ.E (fun y => if y = x then 1 else 0)

theorem mass_nonneg (μ : Prob Ω) (x : Ω) : 0 ≤ μ.mass x :=
  μ.pos _ fun _ => by split <;> simp

theorem via_mass [Fintype Ω] (μ : Prob Ω) (f : Ω → ℝ) :
    μ.E f = ∑ x, μ.mass x * f x := by
  classical
  unfold mass
  rw [← μ.linear_sum univ (fun x y => f x * if y = x then 1 else 0) |>.trans
    (sum_congr rfl fun i _ => (μ.scale _ _).trans (mul_comm _ _))]
  simp

theorem mass_sum [Fintype Ω] (μ : Prob Ω) : ∑ x, μ.mass x = 1 := by
  simpa [const] using (μ.via_mass (fun _ => 1)).symm

theorem congr_on [Finite Ω] (μ : Prob Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < μ.mass x → f x = g x) : μ.E f = μ.E g := by
  let := Fintype.ofFinite Ω
  rw [via_mass, μ.via_mass g]
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.mass_nonneg x).eq_or_lt with hx|hx
  · rw [← hx, zero_mul, zero_mul]
  · rw [h x hx]

theorem commute [Finite Ω] (μ : Prob Ω) (ν : Prob Γ) (f : Ω → Γ → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E (fun x => f x y)) := by
  let := Fintype.ofFinite Ω
  simp_rw [μ.via_mass, ν.linear_sum, ν.scale]

variable [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]

def product (ν : ∀ i, Prob (X i)) : Prob (∀ i, X i) :=
  ofWeights (fun x => ∏ i, (ν i).mass (x i))
    (fun x => prod_nonneg fun i _ => mass_nonneg _ _) (by
      rw [← Fintype.prod_sum (fun i x => (ν i).mass x)]
      simp [mass_sum])

theorem product_test (ν : ∀ i, Prob (X i)) (f : ∀ i, X i → ℝ) :
    (product ν).E (fun x => ∏ i, f i (x i)) = ∏ i, (ν i).E (f i) := by
  change ∑ x : ∀ i, X i, (∏ i, (ν i).mass (x i)) * (∏ i, f i (x i)) = _
  simp_rw [← prod_mul_distrib, ← Fintype.prod_sum (fun i x => (ν i).mass x * f i x), ← via_mass]

theorem product_coord (ν : ∀ i, Prob (X i)) (i : I) (f : X i → ℝ) :
    (product ν).E (fun x => f (x i)) = (ν i).E f := by
  let g : ∀ j, X j → ℝ := Function.update (fun j _ => (1 : ℝ)) i f
  have e (j) (h : j ≠ i) : g j = fun _ => 1 := Function.update_of_ne h _ _
  have e' : g i = f := Function.update_self ..
  have d (x : ∀ j, X j) : ∏ j, g j (x j) = f (x i) := by
    rw [prod_eq_single_of_mem i (mem_univ _), e']
    intro j _ hj
    rw [e j hj]
  have t := product_test ν g
  simp_rw [d] at t
  rw [prod_eq_single_of_mem i (mem_univ _), e'] at t
  · exact t
  · intro j _ hj
    rw [e j hj, const]


section Condition
theorem image_mass (μ : Prob Ω) (π : Ω → Γ) (x : Ω) :
    μ.mass x ≤ (μ.map π).mass (π x) := by
  classical
  unfold mass
  refine μ.mono ?_
  intro y
  change (if y = x then (1 : ℝ) else 0) ≤ if π y = π x then 1 else 0
  by_cases h : y = x
  · simp [h]
  · simp [h]; split <;> simp

variable [Finite Ω] [Finite Γ]

open scoped Classical in
def restrict (μ : Prob Ω) (π : Ω → Γ) (y : Γ) (f : Ω → ℝ) :=
  μ.E (fun x => if π x = y then f x else 0)

open scoped Classical in
def conditional (μ : Prob Ω) (π : Ω → Γ) (y : Γ) : Prob Ω :=
  if h : 0 < (μ.map π).mass y then
    { E := fun f => μ.restrict π y f / (μ.map π).mass y
      const := by
        intro c
        have e : μ.restrict π y (fun _ => c) = c * (μ.map π).mass y := by
          change _ = c * μ.E (fun x => if π x = y then 1 else 0)
          rw [← μ.scale]
          exact μ.congr fun x => by simp
        rw [e, mul_div_cancel_right₀ _ h.ne']
      add := by
        intro f g
        rw [← add_div]
        congr 1
        unfold restrict
        rw [← μ.add]
        exact μ.congr fun x => by split <;> simp
      scale := by
        intro c f
        rw [← mul_div_assoc]
        congr 1
        unfold restrict
        rw [← μ.scale]
        exact μ.congr fun x => by simp
      pos := fun f hf =>
        div_nonneg (μ.pos _ fun x => by split <;> first | exact hf x | exact le_rfl) h.le }
  else μ

omit [Finite Γ] in
theorem conditional_cancel (μ : Prob Ω) (π : Ω → Γ) (y : Γ) (f : Ω → ℝ) :
    (μ.map π).mass y * (μ.conditional π y).E f = μ.restrict π y f := by
  classical
  by_cases h : 0 < (μ.map π).mass y
  · simp only [conditional, dite_eq_left h, mul_div_cancel₀ _ h.ne']
  · have hz := le_antisymm (le_of_not_gt h) ((μ.map π).mass_nonneg y)
    rw [hz, zero_mul, ← μ.const 0]
    apply μ.congr_on
    intro x hx
    have hn : π x ≠ y := by
      rintro rfl
      exact h (lt_of_lt_of_le hx (μ.image_mass π x))
    simp [hn]

theorem total_conditional (μ : Prob Ω) (π : Ω → Γ) (f : Ω → ℝ) :
    (μ.map π).E (fun y => (μ.conditional π y).E f) = μ.E f := by
  classical
  let := Fintype.ofFinite Γ
  rw [via_mass]
  simp_rw [conditional_cancel, restrict]
  rw [← μ.linear_sum univ (fun y x => if π x = y then f x else 0)]
  simp

/-- Draw one observation using μ. Replace the remaining coordinates by sampling
ν conditionally on this observation. Any readout that agrees on matched pairs has
exactly its ν expectation. Null fibres impose no positivity assumption. -/
theorem splice (μ ν : Prob Ω) (π : Ω → Γ)
    (he : ∀ t, (μ.map π).E t = (ν.map π).E t)
    (f : Ω → Ω → ℝ) (g : Ω → ℝ) (hc : ∀ x z, π x = π z → f x z = g z) :
    μ.E (fun x => (ν.conditional π (π x)).E (f x)) = ν.E g := by
  classical
  refine Eq.trans ?_ ((he _).trans (ν.total_conditional π g))
  change _ = μ.E (fun x => (ν.conditional π (π x)).E g)
  apply μ.congr_on
  intro x hx
  have hv : 0 < (ν.map π).mass (π x) := by
    unfold mass
    rw [← he]
    exact lt_of_lt_of_le hx (μ.image_mass π x)
  apply mul_left_cancel₀ hv.ne'
  rw [conditional_cancel, conditional_cancel]
  apply ν.congr
  intro z
  split
  · rename_i hz; exact hc x z hz.symm
  · rfl

end Condition

end Prob

end CHSH.Detector
