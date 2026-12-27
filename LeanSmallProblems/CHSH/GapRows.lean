module
public import LeanSmallProblems.CHSH.IncidenceAtoms
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Two binary partner readouts, with arbitrary first-party answers -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

variable {A : Type*} [Fintype A]

/-- m is the distribution of the row answer, r and s are the two joint plus columns. -/
structure Row (A : Type*) [Fintype A] where
  m : A → ℝ
  r : A → ℝ
  s : A → ℝ
  total : ∑ a, m a = 1
  r0 : ∀ a, 0 ≤ r a
  s0 : ∀ a, 0 ≤ s a
  r1 : ∀ a, r a ≤ m a
  s1 : ∀ a, s a ≤ m a

def cell (m v : A → ℝ) (a : A) (b : Bool) := if b then v a else m a - v a

def tv (f g : A → Bool → ℝ) := (∑ a, ∑ b, |f a b - g a b|) / 2

namespace Row
variable (P : Row A)

def left := cell P.m P.r
def right := cell P.m P.s

def R := ∑ a, P.r a
def S := ∑ a, P.s a

def p := ∑ a, |P.r a + P.s a - P.m a|
def q := ∑ a, |P.r a - P.s a|

def low := ∑ a, max 0 (P.r a + P.s a - P.m a)
def high := ∑ a, min (P.r a) (P.s a)

def Bounds (t : ℝ) := 0 ≤ t ∧ P.R + P.S - 1 ≤ t ∧ t ≤ P.R ∧ t ≤ P.S

def Fits (t : ℝ) : Prop :=
  ∃ u : A → ℝ, ∑ a, u a = t ∧
    ∀ a, 0 ≤ u a ∧ P.r a + P.s a - P.m a ≤ u a ∧ u a ≤ P.r a ∧ u a ≤ P.s a

theorem m0 (a : A) : 0 ≤ P.m a := (P.r0 a).trans (P.r1 a)

theorem p0 : 0 ≤ P.p := sum_nonneg fun _ _ => abs_nonneg _

theorem q0 : 0 ≤ P.q := sum_nonneg fun _ _ => abs_nonneg _

theorem low_le_high : P.low ≤ P.high := by
  refine sum_le_sum fun a _ => max_le (le_min (P.r0 a) (P.s0 a)) ?_
  exact le_min (by linarith [P.s1 a]) (by linarith [P.r1 a])

theorem low_eq : 2 * P.low = P.p + P.R + P.S - 1 := by
  rw [low, p, R, S, ← P.total, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [abs_eq_max_neg]
  grind

theorem high_eq : 2 * P.high = P.R + P.S - P.q := by
  rw [high, R, S, q, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [abs_eq_max_neg]
  grind

theorem triangle : P.p + P.q ≤ 1 := by
  linarith [P.low_eq, P.high_eq, P.low_le_high]

theorem outer : 0 ≤ P.low ∧ P.R + P.S - 1 ≤ P.low ∧ P.high ≤ P.R ∧ P.high ≤ P.S := by
  refine ⟨sum_nonneg fun _ _ => le_max_left _ _, ?_,
    sum_le_sum fun a _ => min_le_left _ _, sum_le_sum fun a _ => min_le_right _ _⟩
  rw [R, S, ← P.total, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_right _ _

def flip : Row A where
  m := P.m
  r := P.r
  s a := P.m a - P.s a
  total := P.total
  r0 := P.r0
  r1 := P.r1
  s0 a := sub_nonneg.mpr (P.s1 a)
  s1 a := sub_le_self _ (P.s0 a)

theorem flip_flip : P.flip.flip = P := by
  simp [flip]

theorem flip_s : P.flip.S = 1 - P.S := by
  simp only [S, flip, sum_sub_distrib, P.total]

theorem flip_low : P.flip.low = P.R - P.high := by
  rw [R, high, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp only [flip]
  grind

theorem flip_high : P.flip.high = P.R - P.low := by
  have h := P.flip.flip_low
  rw [flip_flip] at h
  change P.low = P.R - P.flip.high at h
  linarith

theorem valid_bounds {t : ℝ} (h : P.low ≤ t ∧ t ≤ P.high) : P.Bounds t := by
  obtain ⟨u,v,w,z⟩ := P.outer
  exact ⟨u.trans h.1,v.trans h.1,h.2.trans w,h.2.trans z⟩

end Row

/-- Take an arbitrary submass, including the endpoints of the interval. -/
theorem submass (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) {d : ℝ} (hd : 0 ≤ d)
    (h : d ≤ ∑ a, f a) : ∃ g : A → ℝ, ∑ a, g a = d ∧ ∀ a, 0 ≤ g a ∧ g a ≤ f a := by
  rcases hd.eq_or_lt with rfl | hp
  · exact ⟨fun _ => 0, by simp, fun a => ⟨le_rfl,hf a⟩⟩
  have hs := hp.trans_le h
  refine ⟨fun a => d / (∑ b, f b) * f a, ?_, fun a => ?_⟩
  · rw [← mul_sum, div_mul_cancel₀ _ hs.ne']
  exact ⟨mul_nonneg (div_nonneg hd hs.le) (hf a),
    mul_le_of_le_one_left (hf a) ((div_le_one hs).mpr h)⟩

theorem Row.fits_iff (P : Row A) (t : ℝ) : P.Fits t ↔ P.low ≤ t ∧ t ≤ P.high := by
  constructor
  · rintro ⟨u,rfl,hu⟩
    exact ⟨sum_le_sum fun a _ => max_le (hu a).1 (hu a).2.1,
      sum_le_sum fun a _ => le_min (hu a).2.2.1 (hu a).2.2.2⟩
  rintro ⟨hl,hh⟩
  let l := fun a => max 0 (P.r a + P.s a - P.m a)
  let k := fun a => min (P.r a) (P.s a)
  have hle : ∀ a, l a ≤ k a := fun a =>
    max_le (le_min (P.r0 a) (P.s0 a)) (le_min (by linarith [P.s1 a]) (by linarith [P.r1 a]))
  have hb : t - P.low ≤ ∑ a, (k a - l a) := by
    rw [sum_sub_distrib]
    exact sub_le_sub hh (le_refl P.low)
  obtain ⟨g,hg,hf⟩ := submass _ (fun a => sub_nonneg.mpr (hle a)) (sub_nonneg.mpr hl) hb
  refine ⟨fun a => g a + l a, ?_, fun a => ?_⟩
  · rw [sum_add_distrib, hg]
    exact sub_add_cancel t P.low
  have hu : g a + l a ≤ k a := (le_sub_iff_add_le.mp (hf a).2)
  have hlu : l a ≤ g a + l a := le_add_of_nonneg_left (hf a).1
  exact ⟨(le_max_left _ _).trans hlu, (le_max_right _ _).trans hlu, le_min_iff.mp hu⟩

end CHSH.Gap
