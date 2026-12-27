module
public import LeanSmallProblems.CHSH.TripSupply
public import LeanSmallProblems.CHSH.Parabola

/-! # A common scale for arbitrary signed lists on arbitrary sets of directions -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum Centered.Bundle
set_option synthInstance.maxSize 4096
variable {I : Type*} {n : I → Vec} {p u v : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : I → ℝ}

/-- The baseline and the two slopes scale with the same pair of amplitudes. -/
def Meets (u v scale : ℝ) (d : I → ℝ) (G : Game H n) : Prop :=
  ∀ i, left0 u v + u * scale * d i ≤ G.left G.state i ∧
    right0 u v + v * scale * d i ≤ G.right G.state i

def Both (n : I → Vec) (u v : ℝ) (d : I → ℝ) : Prop :=
  ∃ scale : ℝ, 0 < scale ∧ ∃ G : Game Plan n, Meets u v scale d G

/-- One vector, independent of the index. Its squared norm is charged on every row. -/
def Supported (n : I → Vec) (d : I → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ h, Parabola.Witness (feature ∘ n) (fun i => c * d i) h

def Game.success (G : Game H n) (p : ℝ) (i : I) :=
  (1 + p * G.left G.state i + (1 - p) * G.right G.state i) / 2

def Game.useLabels (G : Game H n) {J : Type*} (a : J → I) : Game H (n ∘ a) where
  A j := G.A (a j)
  B j := G.B (a j)
  C j := G.C (a j)
  pair i j := G.pair (a i) (a j)
  state := G.state
  unit := G.unit

theorem Choice.interior (h : Choice p u v) (hp : 0 < p) (hq : p < 1) : 0 < u ∧ 0 < v := by
  have eq := (slope hp.le hq.le).2.2.2
  have a := h.pos
  have b := h.budget
  constructor
  · rcases h.left.eq_or_lt with e|e
    · have c : 1 - p = priceSlope p := by
        apply mul_right_cancel₀ a.ne'
        unfold S at b ⊢
        rw [← e] at b ⊢
        linarith only [b]
      rw [← c] at eq
      linarith only [eq, sq_pos_of_pos (sub_pos.mpr hq)]
    exact e
  · rcases h.right.eq_or_lt with e|e
    · have c : p = priceSlope p := by
        apply mul_right_cancel₀ a.ne'
        unfold S at b ⊢
        rw [← e] at b ⊢
        linarith only [b]
      rw [← c] at eq
      linarith only [eq, sq_pos_of_pos hp]
    exact e

theorem Choice.baseline_value (h : Choice p u v) :
    (1 + p * left0 u v + (1 - p) * right0 u v) / 2 = optimum p := by
  apply mul_right_cancel₀ h.pos.ne'
  linarith only [h.hit, congrArg (fun a => p * a) (left0_id h.pos),
    congrArg (fun a => (1 - p) * a) (right0_id h.pos)]

theorem Meets.gain {scale : ℝ} {G : Game H n} (m : Meets u v scale d G)
    (h : Choice p u v) (hp : 0 ≤ p) (hq : p ≤ 1) (i : I) :
    optimum p + W.gain p u v * scale / 2 * d i ≤ G.success p i := by
  rw [← h.baseline_value, W.gain, Game.success]
  linarith only [mul_le_mul_of_nonneg_left (m i).1 hp,
    mul_le_mul_of_nonneg_left (m i).2 (sub_nonneg.mpr hq)]

theorem scale_lemma {a r y c b w D : ℝ} {x z : Features}
    (hr : 0 < r) (ha : 2 * r ≤ a) (hD : 0 < D)
    (h : c * y ≤ 2 * ⟪x, z⟫ - ⟪x, x⟫)
    (e : b * D + 2 * a * ⟪r • x, z⟫ - 2 * ⟪r • x, r • x⟫ ≤ D * w) :
    b + a * (r * c / D) * y ≤ w := by
  have q := mul_le_mul_of_nonneg_left h (show 0 ≤ a * r by
    exact mul_nonneg (by linarith) hr.le)
  have d := mul_le_mul_of_nonneg_right ha (show 0 ≤ r * ⟪x, x⟫ from
    mul_nonneg hr.le real_inner_self_nonneg)
  simp only [real_inner_smul_left, real_inner_smul_right] at e
  apply le_of_mul_le_mul_left _ hD
  rw [mul_add, ← mul_assoc D, mul_left_comm D a, mul_div_cancel₀ _ hD.ne']
  linarith only [q, d, e]

/-- The same five amplitudes work for every label, with no support bound
or regularity assumption on the demands. -/
theorem realizes (hn : ∀ i, ⟪n i, n i⟫ = 1) (hu : 0 < u) (hv : 0 < v)
    (hs : Supported n d) :
    ∃ (s : 0 < S u v) (k : Features) (scale : ℝ), 0 < scale ∧ Meets u v scale d (model hn s k) := by
  obtain ⟨c, hc, x, hx⟩ := hs
  let r := min u v / 2
  have hr : 0 < r := by unfold r; positivity
  have hl : 2 * r ≤ u := by unfold r; linarith only [min_le_left u v]
  have hj : 2 * r ≤ v := by unfold r; linarith only [min_le_right u v]
  have s : 0 < S u v := by unfold S; positivity
  have hd := cost_pos s (r • x)
  refine ⟨s, r • x, r * c / cost u v (r • x), by positivity, fun i => ?_⟩
  exact ⟨scale_lemma hr hl hd (hx i) (supply s hn _ i).1,
    scale_lemma hr hj hd (hx i) (supply s hn _ i).2⟩

end CHSH.Trip.W
