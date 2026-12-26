module
public import LeanSmallProblems.BlackHoles.RotationFloorPassage

/-! # A lower bound on k at the crossing of a fixed endpoint
z is the remaining displacement. k(z+p) is monotone near the end.
The low-k comparison is provided by RotationFloorPassage.
-/
@[expose] public section
noncomputable section
namespace RotationFloorGate
open Set

theorem weightSign {z p u g : ℝ} (pz : 0 ≤ z) (pp : 0 ≤ p) (pu : 1 ≤ u)
    (force : -z ≤ g) :
    0 ≤ z + p + (-2 * p / u + (p + g / u)) := by
  have up : 0 < u := by linarith
  field_simp
  nlinarith

theorem weight {k z p : ℝ → ℝ} {l r : ℝ} (lr : l ≤ r)
    (data : ∀ x ∈ Icc l r, 0 < k x ∧ 0 ≤ z x ∧ 0 ≤ p x ∧
      ∃ u g : ℝ, 1 ≤ u ∧ -z x ≤ g ∧ HasDerivAt k (k x) x ∧
        HasDerivAt z (-2 * p x / u) x ∧ HasDerivAt p (p x + g / u) x) :
    k l * (z l + p l) ≤ k r * (z r + p r) := by
  have d : ∀ x ∈ Icc l r, ∃ v ≥ 0, HasDerivAt (fun y => k y * (z y + p y)) v x := by
    intro x hx
    obtain ⟨pk, pz, pp, u, g, pu, fg, dk, dz, dp⟩ := data x hx
    refine ⟨_, ?_, dk.mul (dz.add dp)⟩
    change 0 ≤ k x * (z x + p x) + k x * _
    rw [← mul_add]
    exact mul_nonneg pk.le (weightSign pz pp pu fg)
  choose! v h dv using d
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (dv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h x (interior_subset hx)) (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) lr

/-- The physical speed p/k is antitone, so the remaining distance is
bounded by the initial speed times the growth of k. -/
theorem distance {k z p : ℝ → ℝ} {l r : ℝ} (lr : l < r)
    (endpt : z r = 0)
    (data : ∀ x ∈ Icc l r, 0 < k x ∧ 0 ≤ p x ∧
      ∃ u g : ℝ, 1 ≤ u ∧ g ≤ 0 ∧ HasDerivAt k (k x) x ∧
        HasDerivAt z (-2 * p x / u) x ∧ HasDerivAt p (p x + g / u) x) :
    z l * k l ≤ 2 * p l * (k r - k l) := by
  have d : ∀ x ∈ Icc l r, ∃ v ≤ 0, HasDerivAt (fun y => p y / k y) v x := by
    intro x hx
    obtain ⟨pk, _, u, g, pu, fg, dk, _, dp⟩ := data x hx
    have up : 0 < u := by linarith
    refine ⟨_, ?_, dp.div dk pk.ne'⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg fg up.le) pk.le]
  choose! v h dv using d
  have anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc l r)
    (fun x hx => (dv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h x (interior_subset hx))
  have a : ∀ x ∈ Icc l r, ∃ b ≥ 0, HasDerivAt
      (fun y => z y * k l + 2 * p l * k y) b x := by
    intro x hx
    obtain ⟨pk, pp, u, g, pu, _, dk, dz, _⟩ := data x hx
    have pl := (data l (left_mem_Icc.mpr lr.le)).1
    have m := anti (left_mem_Icc.mpr lr.le) hx hx.1
    rw [div_le_div_iff₀ pk pl] at m
    refine ⟨_, ?_, (dz.mul_const _).add (dk.const_mul _)⟩
    have up : 0 < u := by linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right m up.le,
      mul_le_mul_of_nonneg_left pu (show 0 ≤ p x * k l by positivity)]
  choose! b hb db using a
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
    (fun x hx => (db x hx).continuousAt.continuousWithinAt)
    (fun x hx => (db x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hb x (interior_subset hx)) (left_mem_Icc.mpr lr.le)
      (right_mem_Icc.mpr lr.le) lr.le
  dsimp only at m
  rw [endpt] at m
  linarith

/-- At the crossing z=0 a small p forces k>K. The condition low is the
consequence of the low-k comparison and flatness of q. -/
theorem crossing {k z p : ℝ → ℝ} {l r κ K : ℝ} (lr : l < r)
    (pk : 0 < κ) (big : 0 < K)
    (data : ∀ x ∈ Icc l r, 0 < k x ∧ 0 ≤ z x ∧ 0 ≤ p x ∧
      ∃ u g : ℝ, 1 ≤ u ∧ -z x ≤ g ∧ g ≤ 0 ∧ HasDerivAt k (k x) x ∧
        HasDerivAt z (-2 * p x / u) x ∧ HasDerivAt p (p x + g / u) x)
    (ahead : ∀ x ∈ Ico l r, 0 < z x)
    (endpt : z r = 0) (arrival : 0 < p r)
    (low : ∀ x ∈ Icc l r, k x ≤ κ → 4 * K * p x ≤ κ * z x)
    (tiny : K * p r < κ * z l) : K < k r := by
  by_contra! fail
  have left := left_mem_Icc.mpr lr.le
  have right := right_mem_Icc.mpr lr.le
  have a : k l < κ := by
    by_contra! high
    have bound := weight (k := k) (z := z) (p := p) lr.le (by
      intro x hx
      obtain ⟨t, b, c, u, g, d, e, _, f, h, i⟩ := data x hx
      exact ⟨t, b, c, u, g, d, e, f, h, i⟩)
    rw [endpt] at bound
    have dl := data l left
    nlinarith only [tiny, bound, mul_le_mul_of_nonneg_right high dl.2.1,
      mul_le_mul_of_nonneg_right fail arrival.le, mul_nonneg dl.1.le dl.2.2.1]
  have b : κ < k r := by
    by_contra! h
    have s := low r right h
    rw [endpt] at s
    nlinarith [mul_pos big arrival]
  have cont : ContinuousOn k (Icc l r) := by
    intro x hx
    obtain ⟨_, _, _, _, _, _, _, _, dk, _⟩ := data x hx
    exact dk.continuousAt.continuousWithinAt
  obtain ⟨x, hx, hit⟩ := intermediate_value_Icc lr.le cont
    (show κ ∈ Icc (k l) (k r) from ⟨a.le, b.le⟩)
  have xr : x < r := hx.2.lt_of_ne (by rintro rfl; linarith)
  have m := distance (k := k) (p := p) xr endpt (by
    intro y hy
    obtain ⟨t, _, c, u, g, d, _, e, f, h, i⟩ := data y ⟨hx.1.trans hy.1, hy.2⟩
    exact ⟨t, c, u, g, d, e, f, h, i⟩)
  rw [hit] at m
  have px := (data x hx).2.2.1
  nlinarith only [low x hx hit.le, m, mul_le_mul_of_nonneg_left fail px,
    mul_nonneg px pk.le, mul_pos pk (ahead x ⟨hx.1, xr⟩)]

end RotationFloorGate
