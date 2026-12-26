module
public import LeanSmallProblems.CHSH.DetectorProbe

/-! # Arbitrary click laws. Membership, finite separation and joint simulation -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

open CHSH.Quantum.Shared.Unified

variable {I : Type*} {X A : I → Type*}

abbrev Mask (X : I → Type*) := (∀ i, X i) → (I → Bool) → ℝ

abbrev Legal (X : I → Type*) := {C : Marks X // Allowed C}

variable [DecidableEq I] [Fintype I]

def Stochastic (T : Mask X) : Prop :=
  (∀ x w, 0 ≤ T x w) ∧ ∀ x, ∑ w, T x w = 1

/-- Convex hull of the legal deterministic detector tables. All settings are
coupled through a single probability law L. -/
def Hull (T : Mask X) : Prop :=
  ∃ L : Prob (Legal X), ∀ (x : ∀ i, X i) (f : (I → Bool) → ℝ),
    L.E (fun C => f (flags C.val x)) = ∑ w, T x w * f w

omit [DecidableEq I] [Fintype I] in
theorem Allowed.plans [Nonempty I] [∀ i, Nonempty (X i)] {C : Marks X} (h : Allowed C) :
    ∃ (g : ∀ i, X i) (j : I), ∀ i, i ≠ j → ∀ z, C i z = true → z = g i := by
  classical
  have hsi : ∃ j, ∀ i, i ≠ j → Single (C i) := by
    by_cases ha : ∀ i, Single (C i)
    · exact ⟨Classical.arbitrary I, fun i _ => ha i⟩
    · push Not at ha
      obtain ⟨j, hj⟩ := ha
      exact ⟨j, fun i hi => (h i j hi).resolve_right hj⟩
  obtain ⟨j, hj⟩ := hsi
  have hg (i : I) : ∃ y, i ≠ j → ∀ z, C i z = true → z = y := by
    by_cases he : ∃ y, C i y = true
    · obtain ⟨y, hy⟩ := he
      exact ⟨y, fun h' z hz => hj i h' z y hz hy⟩
    · exact ⟨Classical.arbitrary _, fun _ z hz => (he ⟨z, hz⟩).elim⟩
  choose g hG using hg
  exact ⟨g, j, hG⟩

theorem NS.local_of_hull [Nonempty I] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (A i)] {P : Source X A} (h : NS P) {T : Mask X} (ht : Hull T) :
    Local P T := by
  obtain ⟨μ, hμ⟩ := ht
  choose g j hj using fun c : Legal X => c.property.plans
  choose L hL using fun c : Legal X => h.star (g c) (j c) c.val (hj c)
  refine ⟨μ.bind L, fun x f => ?_⟩
  change μ.E (fun c => (L c).E (fun d => f (ask d x))) = _
  simp_rw [hL]
  exact hμ _ (fun w => (P x).E (fun a => f (blank w a)))

section Price

variable [∀ i, Fintype (X i)]

/-- One signed price for each input and flag pattern. -/
def ValidPrice (z : Mask X) : Prop :=
  ∀ C : Marks X, Allowed C → ∑ x, z x (flags C x) ≤ 0

def value (T z : Mask X) : ℝ := ∑ x, ∑ w, T x w * z x w

theorem Hull.valid {T : Mask X} (h : Hull T) {z : Mask X} (hz : ValidPrice z) :
    value T z ≤ 0 := by
  obtain ⟨μ, hμ⟩ := h
  have he := μ.mono (f := fun C => ∑ x, z x (flags C.val x)) (g := fun _ => 0)
    (fun C => hz _ C.property)
  rw [μ.const, μ.linear_sum] at he
  simpa only [value, hμ] using he

/-- Eliminate all mixture weights with the finite equality prices proved for arbitrary
nonnegative systems in the single-receiver project. -/
theorem hull_of_prices [∀ i, Nonempty (X i)] {T : Mask X} (ht : Stochastic T)
    (hv : ∀ z, ValidPrice z → value T z ≤ 0) : Hull T := by
  classical
  let col (C : Legal X) (k : (∀ i, X i) × (I → Bool)) : ℝ := if k.2 = flags C.val k.1 then 1 else 0
  let y (k : (∀ i, X i) × (I → Bool)) := T k.1 k.2
  obtain ⟨V, hV⟩ := finite_eq_prices col univ
  have hprice (p) (hp : p ∈ V) (C : Legal X) : p ⬝ᵥ col C ≤ 0 := by
    apply (hV _).mpr _ p hp
    exact ⟨fun D => if D = C then 1 else 0, by intro D; simp; split <;> simp,
      by simp [ite_smul]⟩
  have test : Pass V y := by
    intro p hp
    let z : Mask X := fun x w => p (x, w)
    have hz : ValidPrice z := by
      intro C hC
      have t := hprice p hp ⟨C, hC⟩
      simpa [dotProduct, Fintype.sum_prod_type, z, col] using t
    have e := hv z hz
    simpa [dotProduct, Fintype.sum_prod_type, value, z, y, mul_comm] using e
  obtain ⟨c, hc, eq⟩ := (hV y).mp test
  have f (x : ∀ i, X i) (g : (I → Bool) → ℝ) :
      ∑ C : Legal X, c C * g (flags C.val x) = ∑ w, T x w * g w := by
    have e (w) : T x w = ∑ C, c C * col C (x, w) := by
      change y (x, w) = _
      rw [eq, Finset.sum_apply]
      rfl
    simp_rw [e, sum_mul]
    rw [sum_comm (f := fun w C => c C * col C (x, w) * g w)]
    simp [col]
  have one : ∑ C, c C = 1 := by
    simpa [ht.2] using f (fun _ => Classical.arbitrary _) (fun _ => 1)
  exact ⟨Prob.ofWeights c hc one, f⟩

theorem hull_iff_prices [∀ i, Nonempty (X i)] {T : Mask X} (ht : Stochastic T) :
    Hull T ↔ ∀ z, ValidPrice z → value T z ≤ 0 :=
  ⟨fun h _ => h.valid, hull_of_prices ht⟩

end Price

end CHSH.Detector
