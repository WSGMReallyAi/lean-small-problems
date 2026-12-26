module
public import LeanSmallProblems.CHSH.SharedRectangleBalance

/-! # Eliminating the ordinary word and endpoint variables

An ordinary alphabet and the first endpoint have a preferred zero.  Their
nonzero letters can have different types in every coordinate.  The signed
correction scores here are already divided by four as in the note. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Rectangle

section Letter

variable {D : Type*}

def read (v : Option D) (g : D → ℝ) : ℝ := v.elim 0 g

def signed [Fintype D] [DecidableEq D] (v : Option D) (g : D → ℝ) : ℝ :=
  ∑ t, (2 * (if v = some t then 1 else 0) - 1) * g t

theorem signed_eq [Fintype D] [DecidableEq D] (v : Option D) (g : D → ℝ) :
    signed v g = 2 * read v g - ∑ t, g t := by
  cases v <;> simp [signed, read, sub_mul, sum_sub_distrib]

theorem single_cost [Fintype D] [DecidableEq D] (v : Option D) (L : ℝ) (X : D → ℝ) :
    (if v = none then L else 0) + signed v X =
    read v (fun t => 2 * X t - L) + (L - ∑ t, X t) := by
  rw [signed_eq]
  cases v <;> simp [read]
  ring

end Letter

variable {I T Y : Type*} [Fintype I] [Fintype T] [DecidableEq T]
variable {H : I → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

abbrev Ordinary (H : I → Type*) := (i : I) → Option (H i)

def zero (H : I → Type*) : Ordinary H := fun _ => none

abbrev Coeff (H : I → Type*) (Y : Type*) := (i : I) → H i → Y → ℝ

def additive (A : Coeff H Y) (u : Ordinary H) (y : Y) : ℝ :=
  ∑ i, read (u i) (fun t => A i t y)

def total (A : Coeff H Y) (y : Y) : ℝ := ∑ i, ∑ t, A i t y

def coeff (L : I → ℝ) (X : Coeff H Y) : Coeff H Y :=
  fun i t y => 2 * X i t y - L i

def charge (H : I → Type*) [∀ i, Fintype (H i)] (L : I → ℝ) : ℝ :=
  ∑ i, ((Fintype.card (H i) : ℝ) / 2 - 1) * L i

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem additive_zero (A : Coeff H Y) (y : Y) : additive A (zero H) y = 0 := by
  simp [zero, additive, read]

theorem ordinary_cost (L : I → ℝ) (X : Coeff H Y) (u : Ordinary H) (y : Y) :
    (∑ i, ((if u i = none then L i else 0) + signed (u i) (fun t => X i t y))) =
    additive (coeff L X) u y - total (coeff L X) y / 2 - charge H L := by
  unfold additive total charge coeff
  rw [sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [single_cost, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  ring

variable (P : Ordinary H → Option T → Y → ℝ) (L : I → ℝ) (W : Option T → ℝ)
  (E : Y → ℝ) (X : Coeff H Y) (V : T → Y → ℝ)

def score (u : Ordinary H) (z : Option T) (y : Y) : ℝ :=
  P u z y - (∑ i, ((if u i = none then L i else 0) + signed (u i) (fun t => X i t y)))
    - (W z + E y) / 2 + signed z (fun s => V s y)

theorem score_eq (u : Ordinary H) (z : Option T) (y : Y) :
    score P L W E X V u z y =
      (P u z y - additive (coeff L X) u y) + charge H L -
      (E y - total (coeff L X) y) / 2 - W z / 2 +
      2 * read z (fun s => V s y) - ∑ s, V s y := by
  rw [score, ordinary_cost, signed_eq]
  ring

/-- The signed residual of any ordinary word is obtained by comparing
two scores with the same endpoint letters. -/
theorem residual (hP : ∀ z y, P (zero H) z y = 0) (u : Ordinary H) (z : Option T) (y : Y) :
    P u z y - additive (coeff L X) u y =
      score P L W E X V u z y - score P L W E X V (zero H) z y := by
  rw [score_eq, score_eq, hP, additive_zero]
  ring

theorem endpoint_diff (hP : ∀ z y, P (zero H) z y = 0) (s : T) (y : Y) :
    2 * (V s y - (W (some s) - W none) / 4) =
      score P L W E X V (zero H) (some s) y - score P L W E X V (zero H) none y := by
  rw [score_eq, score_eq, hP, hP]
  simp [read]
  ring

def Flat : Prop :=
  ∀ u z y u' z' y', score P L W E X V u z y = score P L W E X V u' z' y'

def Spread (ε : ℝ) : Prop :=
  ∀ u z y u' z' y', |score P L W E X V u z y - score P L W E X V u' z' y'| ≤ ε

/-- Equivalence between constant height and the three families of
equations in section 7 of the note. No sign assumptions are needed. -/
theorem flat_iff (hP : ∀ z y, P (zero H) z y = 0) :
    Flat P L W E X V ↔
    (∀ u z y, P u z y = additive (coeff L X) u y) ∧
    (∀ s y, V s y = (W (some s) - W none) / 4) ∧
    (∀ y y', E y - total (coeff L X) y = E y' - total (coeff L X) y') := by
  constructor
  · intro hf
    have hv (s : T) (y : Y) : V s y = (W (some s) - W none) / 4 := by
      have h := endpoint_diff P L W E X V hP s y
      rw [hf _ _ _ (zero H) none y] at h
      linarith
    refine ⟨fun u z y => sub_eq_zero.mp ?_, hv, fun y y' => ?_⟩
    · rw [residual P L W E X V hP, hf u z y (zero H) z y, sub_self]
    · have h := hf (zero H) none y (zero H) none y'
      simp only [score_eq, hP, additive_zero, hv, read, Option.elim] at h
      linarith
  · rintro ⟨hp, hv, he⟩ u z y u' z' y'
    have hw (z : Option T) :
        2 * read z (fun s => (W (some s) - W none) / 4) = W z / 2 - W none / 2 := by
      cases z <;> simp [read]
      ring
    simp only [score_eq, hp, sub_self, hv, hw, he y y']
    ring

theorem endpoint_bound (hP : ∀ z y, P (zero H) z y = 0)
    {ε : ℝ} (h : Spread P L W E X V ε) (s : T) (y : Y) :
    |V s y - (W (some s) - W none) / 4| ≤ ε / 2 := by
  have p := h (zero H) (some s) y (zero H) none y
  rw [← endpoint_diff P L W E X V hP, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at p
  linarith

theorem letter_bound (hP : ∀ z y, P (zero H) z y = 0)
    {ε : ℝ} (h : Spread P L W E X V ε) (y y' : Y) :
    |(E y - total (coeff L X) y) - (E y' - total (coeff L X) y')| ≤
      2 * (1 + Fintype.card T : ℝ) * ε := by
  have hv (s : T) : |V s y - V s y'| ≤ ε := by
    have h1 := abs_le.mp (endpoint_bound P L W E X V hP h s y)
    have h2 := abs_le.mp (endpoint_bound P L W E X V hP h s y')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : |(∑ s, V s y) - ∑ s, V s y'| ≤ (Fintype.card T : ℝ) * ε := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => hv s).trans (by simp))
  have hx := h (zero H) none y (zero H) none y'
  simp only [score_eq, hP, additive_zero, read, Option.elim] at hx
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CHSH.Quantum.Shared.Rectangle
