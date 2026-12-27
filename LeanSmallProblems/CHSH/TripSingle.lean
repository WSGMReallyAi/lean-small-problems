module
public import LeanSmallProblems.CHSH.TripNormal

/-! # One fixed Pauli rule and one pure state suffice for every feasible ray -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W.Coherent

open scoped RealInnerProductSpace
open CHSH.Quantum Spin
set_option synthInstance.maxSize 4096
variable {I : Type*} {n : I → Vec} {p u v : ℝ}

variable {d : I → ℝ}

theorem lower_pair (hn : ∀ i, ⟪n i, n i⟫ = 1) (h : 0 < S u v) (k : Features) (i : I) :
    let G := play hn h k
    let N := normSq u v k
    left0 u v * N + 2 * u * ⟪k, feature (n i)⟫ - 3 * ⟪k, k⟫ ≤ N * G.left G.state i ∧
    right0 u v * N + 2 * v * ⟪k, feature (n i)⟫ - 3 * ⟪k, k⟫ ≤ N * G.right G.state i := by
  obtain ⟨P, B⟩ := power_range k
  have z : 0 ≤ ⟪action k (n i), action k (n i)⟫ := real_inner_self_nonneg
  constructor
  · have a : left0 u v ≤ 1 := by
      rw [left0, div_le_iff₀ h, S]
      linarith only [sq_nonneg u]
    rw [play_left hn h k i, normSq, second, hn i]
    linarith only [z, B, left0_id h, mul_le_mul_of_nonneg_right a P]
  · have a : right0 u v ≤ 1 := by
      rw [right0, div_le_iff₀ h, S]
      linarith only [sq_nonneg v]
    rw [play_right hn h k i, normSq, second, hn i]
    linarith only [z, B, right0_id h, mul_le_mul_of_nonneg_right a P]

theorem translate {a r c y b w N : ℝ} {x z : Features}
    (hr : 0 < r) (ha : 3 * r ≤ a) (hN : 0 < N)
    (h : c * y ≤ 2 * ⟪x, z⟫ - ⟪x, x⟫)
    (e : b * N + 2 * a * ⟪r • x, z⟫ - 3 * ⟪r • x, r • x⟫ ≤ N * w) :
    b + a * (r * c / N) * y ≤ w := by
  have q := mul_le_mul_of_nonneg_left h (show 0 ≤ a * r from mul_nonneg (by linarith) hr.le)
  have d := mul_le_mul_of_nonneg_right ha (show 0 ≤ r * ⟪x, x⟫ from
    mul_nonneg hr.le real_inner_self_nonneg)
  simp only [real_inner_smul_left, real_inner_smul_right] at e
  apply le_of_mul_le_mul_left _ hN
  rw [mul_add, ← mul_assoc N, mul_left_comm N a, mul_div_cancel₀ _ hN.ne']
  linarith only [q, d, e]

theorem realize (hn : ∀ i, ⟪n i, n i⟫ = 1) (hu : 0 < u) (hv : 0 < v)
    (hs : Supported n d) : Single n u v d := by
  obtain ⟨c, hc, x, hx⟩ := hs
  let r := min u v / 3
  have hr : 0 < r := by unfold r; positivity
  have hl : 3 * r ≤ u := by unfold r; linarith only [min_le_left u v]
  have hj : 3 * r ≤ v := by unfold r; linarith only [min_le_right u v]
  have s : 0 < S u v := by unfold S; positivity
  have hd := norm_pos s (r • x)
  refine ⟨hn, s, r • x, r * c / normSq u v (r • x), by positivity, fun i => ?_⟩
  exact ⟨translate hr hl hd (hx i) (lower_pair hn s _ i).1,
    translate hr hj hd (hx i) (lower_pair hn s _ i).2⟩

/-- The average tests can each use a fresh Hilbert space in an arbitrary universe.
The conclusion uses fixed axes and no classical or coherent flag. -/
theorem extract (hn : ∀ i, ⟪n i, n i⟫ = 1) (hp : 0 < p) (hq : p < 1)
    (h : Choice p u v) {δ : ℝ} (hd : 0 < δ) (m : AverageAt n p d δ) :
    Single n u v d := by
  obtain ⟨hu, hv⟩ := h.interior hp hq
  exact realize hn hu hv ⟨δ / 27, by positivity, common_of_average hn hp.le hq.le m⟩

theorem unflagged (hn : ∀ i, ⟪n i, n i⟫ = 1) (hp : 0 < p) (hq : p < 1)
    (h : Choice p u v) : (∃ δ : ℝ, 0 < δ ∧ AverageAt.{_, 0} n p d δ) ↔ Single n u v d := by
  constructor
  · exact fun ⟨_, hd, m⟩ => extract hn hp hq h hd m
  rintro ⟨_, _, _, c, hc, m⟩
  have hg := h.gain_pos hp hq
  exact ⟨gain p u v * c / 2, by positivity, Game.average_at _ (m.gain h hp.le hq.le)⟩

theorem single_iff (hn : ∀ i, ⟪n i, n i⟫ = 1) (hp : 0 < p) (hq : p < 1)
    (h : Choice p u v) : Single n u v d ↔ Supported n d :=
  (unflagged hn hp hq h).symm.trans ((compression hn hp hq h).trans (profile_iff hn hp hq h))

end CHSH.Trip.W.Coherent
