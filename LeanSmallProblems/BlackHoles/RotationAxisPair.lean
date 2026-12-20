module
public import LeanSmallProblems.BlackHoles.RotationAxisDamping

/-! # The two spherical profiles in the ordinary axis problem -/
@[expose] public section
noncomputable section
namespace RotationAxisPair

structure Data where
  m : ℝ
  h : ℝ
  d : ℝ
  f : ℝ
  z : ℝ
  n : ℝ
  a : ℝ
  p : ℝ

def read (l y h j v u : ℝ) : Data :=
  ⟨2 * u, h, 2 * (y + h - 2 * v), 2 - h - j, h - j,
   4 * u - h - j, 2 * (y + h - 2 * v) - h - j, l + (y + h) / 2⟩

def compatible (l y h j v u : ℝ) (x : Data) : Prop :=
  x.m = 2 * u ∧ x.h = h ∧ y = x.d / 2 - x.h + 2 * v ∧
  j + x.h = 2 - x.f ∧ j = x.h - x.z ∧ x.f = x.n - 2 * x.m + 2 ∧
  x.a = x.d + x.f - 2 ∧ x.p = l + v + x.d / 4

theorem reconstruct (l y h j v u : ℝ) (x : Data) :
    compatible l y h j v u x ↔ x = read l y h j v u := by
  constructor
  · rcases x with ⟨m, b, d, f, z, n, a, p⟩
    simp only [compatible, read, Data.mk.injEq]
    rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro rfl
    simp only [compatible, read]
    repeat' first | constructor | linarith

theorem budgets {x l y h j v u : ℝ} (hx : x = h - j) :
    (read l y h j v u).f - (read l y h j v u).z = 2 - 2 * h ∧
    (read l y h j v u).z = x := by
  simp only [read]
  constructor <;> linarith

theorem criterion {s y h p p₀ f : ℝ} (hs : p = -s + (y + h) / 2)
    (hf : f = 2 * (p₀ - p)) :
    f + y = 2 * s + 2 * p₀ - h := by
  linarith

theorem defect {s y h f c b : ℝ} (he : f + y = 2 * s + b - h)
    (hy : c ≤ y) (hh : 0 ≤ h) : f ≤ 2 * s + b - c := by
  linarith

theorem distinct (s : ℝ) :
    let x := read (-s) (s + 1) 1 0 (s / 2) (1 / 2)
    let y := read (-s) (s + 1) 1 0 (3 * s / 8) (3 / 8)
    x.f = y.f ∧ x.m ≠ y.m ∧ x.d = 4 ∧ y.d = 4 + s / 2 ∧
    x.m ^ 2 ≤ 2 * x.n ∧ y.m ^ 2 ≤ 2 * y.n := by
  dsimp [read]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

end RotationAxisPair
