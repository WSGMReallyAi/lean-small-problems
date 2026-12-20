module

public import LeanSmallProblems.CHSH.SharedBudget

/-! # Noisy small-angle profiles in vector units

The noise parameter is 1/t - 1. For three eligible inputs the signs
modulo global negation give four cells. The auxiliary cone here consists
of nonnegative four-tuples with no entry larger than the sum of the rest.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Profile

/-- At most two nonconstant eligible sites. B is twice their width product. -/
def cost (B C l v : ℝ) :=
  √((max 0 (B - l + v))^2 + (max 0 (C - v))^2)

def value (B C l : ℝ) :=
  if C ≤ B - l then √((B-l)^2 + C^2) else max 0 (B+C-l) / √2

variable {B C l : ℝ}

theorem two_optimum (hc : 0 ≤ C) :
    IsLeast {d | ∃ v, 0 ≤ v ∧ v ≤ C ∧ d = cost B C l v} (value B C l) := by
  unfold value
  split
  · rename_i h
    have hb : 0 ≤ B-l := by linarith
    refine ⟨⟨0,le_rfl,hc,?_⟩,?_⟩
    · simp [cost, max_eq_right hb, max_eq_right hc]
    · rintro _ ⟨v,hv,hw,rfl⟩
      unfold cost
      rw [max_eq_right (by linarith : 0 ≤ B-l+v), max_eq_right (sub_nonneg.mpr hw)]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right h hv, sq_nonneg v])
  · rename_i h
    constructor
    · by_cases e : B+C ≤ l
      · refine ⟨C,hc,le_rfl,?_⟩
        simp [cost, max_eq_left (by linarith : B+C-l ≤ 0),
          max_eq_left (by linarith : B-l+C ≤ 0)]
      · let v := (C-B+l)/2
        have hv : 0 ≤ v := by unfold v; linarith
        have hw : v ≤ C := by unfold v; linarith
        refine ⟨v,hv,hw,?_⟩
        rw [cost, max_eq_right (by linarith : 0 ≤ B+C-l),
          max_eq_right (by unfold v; linarith : 0 ≤ B-l+v), max_eq_right (sub_nonneg.mpr hw)]
        apply (sq_eq_sq₀ (by apply div_nonneg <;> [linarith; positivity]) (by positivity)).mp
        rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
        unfold v
        ring
    · rintro _ ⟨v,hv,hw,rfl⟩
      unfold cost
      rw [max_eq_right (sub_nonneg.mpr hw)]
      let x := max 0 (B-l+v)
      have hx : 0 ≤ x := le_max_left _ _
      have he : max 0 (B+C-l) ≤ x + (C-v) :=
        max_le (by linarith) (by linarith [show B-l+v ≤ x from le_max_right _ _])
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
      nlinarith [pow_le_pow_left₀ (le_max_left 0 (B+C-l)) he 2, sq_nonneg (x-(C-v))]

theorem two_zero (hc : 0 ≤ C) :
    value B C l = 0 ↔ B+C ≤ l := by
  unfold value
  split
  · rename_i h
    rw [Real.sqrt_eq_zero (by positivity)]
    constructor
    · intro e
      nlinarith [sq_nonneg (B-l),sq_nonneg C]
    · intro e
      rw [show B-l = 0 by linarith, show C = 0 by linarith]
      norm_num
  · rw [div_eq_zero_iff]
    have hn : √(2:ℝ) ≠ 0 := by positivity
    simp [hn]

def Four (x y z w : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧ x ≤ y+z+w ∧ y ≤ x+z+w ∧ z ≤ x+y+w ∧ w ≤ x+y+z

def Box (a b c l d : ℝ) : Prop :=
  ∃ x y z w, Four x y z w ∧ |x-l| ≤ d ∧ |y+a-l| ≤ d ∧ |z+b-l| ≤ d ∧ |w+c-l| ≤ d

/-- a,b,c are the three nontrivial cut values, in any order. -/
theorem three_iff {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Box a b c l d ↔ max 0 (max (max a (max b c) - l) ((a+b+c)/4 - l/2)) ≤ d := by
  simp only [Box, Four, abs_le, max_le_iff, sub_le_iff_le_add]
  constructor
  · rintro ⟨x,y,z,w,⟨hx,hy,hz,hw,h,_⟩,u,v,r,s⟩
    refine ⟨?_,⟨⟨?_,⟨?_,?_⟩⟩,?_⟩⟩ <;> linarith
  · rintro ⟨hd,⟨⟨ha',hb',hc'⟩,hp⟩⟩
    let y := l+d-a
    let z := l+d-b
    let w := l+d-c
    have hy : 0 ≤ y := by unfold y; linarith
    have hz : 0 ≤ z := by unfold z; linarith
    have hw : 0 ≤ w := by unfold w; linarith
    refine ⟨min (l+d) (y+z+w),y,z,w,?_⟩
    rcases le_total (l+d) (y+z+w) with e|e
    · rw [min_eq_left e]
      unfold y z w at *
      repeat' first | constructor | linarith
    · rw [min_eq_right e]
      unfold y z w at *
      repeat' first | constructor | linarith

end CHSH.Quantum.Shared.Profile
