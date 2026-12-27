module
public import LeanSmallProblems.BlackHoles.RotationPoolLap

/-! # Reading a certificate from the Gram matrix alone -/
@[expose] public section
noncomputable section
namespace RotationPoolRange
open RotationPoolRow RotationPoolLap RotationVectorBridge

variable {ι : Type*} {G : ι → ι → ℝ} {b : ℝ} {u τ σ : ι → ℝ}

structure Bounds (G : ι → ι → ℝ) (b : ℝ) (u : ι → ℝ) : Prop where
  pos : 0 < b
  top : b ≤ 2
  diag : ∀ i, 0 ≤ G i i
  cap : ∀ i, G i i ≤ 3 + b
  lo : ∀ i, 0 < u i
  hi : ∀ i, u i ≤ 1
  excess : ∀ i, (1 - u i) * (G i i - 3) ≤ (4 - b) * u i
  left : ∀ i j, i ≠ j → 4 * u i ≤ 1 + G i j
  right : ∀ i j, i ≠ j → 2 * u i ≤ 1 - G i j

def base (u : ι → ℝ) (i : ι) := (1 - u i) / u i

def weight (G : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :=
  if G i i < 3 then 50 + 4 * base u i else base u i

theorem ofBounds (h : Bounds G b u) : RotationPoolRow.Test G b (weight G u) (base u) := by
  have hp (i : ι) : 0 ≤ base u i :=
    div_nonneg (sub_nonneg.mpr (h.hi i)) (h.lo i).le
  have id (i : ι) : 1 + base u i = 1 / u i := by
    unfold base
    have := h.lo i
    field_simp
    ring
  refine ⟨h.pos, h.top, h.diag, h.cap, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold weight
    split <;> linarith [hp i]
  · intro i
    unfold weight
    split <;> nlinarith [hp i, h.diag i]
  · intro i
    unfold weight
    split
    · nlinarith [hp i, h.top]
    · unfold base
      rw [div_mul_eq_mul_div, div_le_iff₀ (h.lo i)]
      exact h.excess i
  · intro i he
    simp only [weight, he, ite_true]
    linarith [hp i]
  · intro i j he
    rw [id, div_mul_eq_mul_div, le_div_iff₀ (h.lo i), one_mul]
    exact h.left i j he
  · intro i j he
    rw [id, div_mul_eq_mul_div, le_div_iff₀ (h.lo i), one_mul]
    exact h.right i j he

theorem toBounds (h : RotationPoolRow.Test G b τ σ) :
    Bounds G b (fun i => 1 / (1 + σ i)) := by
  have hw (i : ι) : 0 < 1 + σ i := by linarith [h.nonneg i]
  refine ⟨h.pos, h.top, h.diag, h.cap, fun i => one_div_pos.mpr (hw i),
    fun i => (div_le_one (hw i)).mpr (by linarith [h.nonneg i]), ?_, ?_, ?_⟩
  · intro i
    have hi := hw i
    field_simp
    by_cases e : 3 ≤ G i i
    · linarith only [h.strong i, mul_le_mul_of_nonneg_right (h.weight i) (sub_nonneg.mpr e)]
    · nlinarith [h.nonneg i, h.top]
  · intro i j he
    rw [← mul_div_assoc, div_le_iff₀ (hw i)]
    linarith only [h.left i j he]
  · intro i j he
    rw [← mul_div_assoc, div_le_iff₀ (hw i)]
    linarith only [h.right i j he]

/-- No lower bound on the squared length of any row is needed. -/
theorem uniform (hb : 0 < b) (hu : b ≤ 2) (hd : ∀ i, 0 ≤ G i i)
    (hc : ∀ i, G i i ≤ 3 + b)
    (hl : ∀ i j, i ≠ j → b - 1 ≤ G i j)
    (hr : ∀ i j, i ≠ j → G i j ≤ 1 - b / 2) :
    Bounds G b (fun _ => b / 4) := by
  refine ⟨hb, hu, hd, hc, fun _ => by linarith, fun _ => by linarith, ?_, ?_, ?_⟩
  · intro i
    nlinarith [mul_le_mul_of_nonneg_left (hc i) (show 0 ≤ 1 - b / 4 by linarith)]
  · intro i j he
    linarith [hl i j he]
  · intro i j he
    linarith [hr i j he]

/-- A method bound, not an obstruction to existence of a black hole. -/
theorem ceiling (h : Bounds G b u) (i j : ι) (he : i ≠ j) :
    G i i ≤ 13 / 3 ∧ G i i ≤ 4 + G i j ∧ G i i ≤ 5 - 2 * G i j := by
  have e : G i i - 3 ≤ 4 * u i := by
    linarith only [h.excess i,
      mul_le_mul_of_nonneg_right (h.cap i) (h.lo i).le]
  constructor
  · linarith [h.left i j he, h.right i j he]
  · constructor <;> linarith [h.left i j he, h.right i j he]

variable [Fintype ι]

theorem gainBound (h : Bounds G b u) {B : ℝ} (x q : ι → ℝ)
    (hx : ∀ i, 1 + (1 + G i i) * x i ^ 2 ≤ B) :
    sqn q ≤ B * gain G b x q := by
  unfold sqn gain
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have d := h.diag i
  have e : 0 < 1 + (1 + G i i) * x i ^ 2 := by positivity
  have k : 1 - frac (G i i) (x i) = 1 / (1 + (1 + G i i) * x i ^ 2) := by
    unfold frac
    field_simp
    ring
  rw [k, ← mul_assoc, ← mul_assoc, ← mul_div_assoc, mul_one]
  have l : 1 ≤ B * (4 - b) / (1 + (1 + G i i) * x i ^ 2) := by
    rw [le_div_iff₀ e]
    nlinarith [hx i, h.top]
  simpa using mul_le_mul_of_nonneg_right l (sq_nonneg (q i))

/-- Once the potentials are bounded, the comparison controls the full source. -/
theorem control [DecidableEq ι] (h : Bounds G b u) {B : ℝ} (hb : 1 ≤ B)
    (x y p q X Y : ι → ℝ) (U V T S z : ℝ)
    (hx : ∀ i, 1 + (1 + G i i) * x i ^ 2 ≤ B)
    (hy : ∀ i, 1 + (1 + G i i) * y i ^ 2 ≤ B) :
    let τ := weight G u
    sqn p + sqn q + 2 * z ^ 2 ≤ B *
      (side G b τ x p q X U T z + side G b τ y q p Y V S (-z) +
        mass G τ x q z + mass G τ y p (-z)) := by
  have t : 1 ≤ B * (3 - b) := by nlinarith [h.top]
  linarith only [gainBound h x q hx, gainBound h y p hy,
    mul_le_mul_of_nonneg_right t (sq_nonneg z),
    mul_le_mul_of_nonneg_left (comparison (ofBounds h) x y p q X Y U V T S z)
      (show 0 ≤ B by linarith)]

end RotationPoolRange
