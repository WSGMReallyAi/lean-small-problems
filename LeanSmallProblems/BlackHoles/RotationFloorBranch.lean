module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! # From open shooting branches to the whole nonextremal mass set
The analytic endpoint limit, variational approximation and reconstruction
are hypotheses. See notes/rotation-hole.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorBranch
open Set Filter Topology

theorem optical {t v h V : ℝ} (ht : h < t) (hp : 0 ≤ h)
    (he : t ^ 2 + v ^ 2 = h ^ 2 + 4 * V) :
    (2*t*V)^2 - V * (t^2 + v^2) * (t^2-h^2) = V*h^2*v^2 ∧
    V * (t^2 + v^2) * (t^2-h^2) ≤ (2*t*V)^2 := by
  have hv : 0 ≤ V := by nlinarith [sq_nonneg v]
  have eq : (2*t*V)^2 - V * (t^2 + v^2) * (t^2-h^2) = V*h^2*v^2 := by
    linear_combination -V*t^2 * he
  exact ⟨eq, sub_nonneg.mp (eq.symm ▸ (show 0 ≤ V*h^2*v^2 by positivity))⟩

def Returns (S : Set ℝ) (m : ℝ) : Prop :=
  ∃ (a b : ℝ) (f : ℝ → ℝ), a < b ∧ ContinuousOn f (Ioc a b) ∧
    MapsTo f (Ioc a b) S ∧ f b = m ∧ Tendsto f (𝓝[>] a) (𝓝 2)

theorem fill {S : Set ℝ} {m : ℝ} (r : Returns S m) : Ico m 2 ⊆ S := by
  obtain ⟨a,b,f,hab,hc,hs,he,hl⟩ := r
  intro y hy
  have ev : ∀ᶠ z in 𝓝[>] a, a < z ∧ z < b ∧ y < f z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab),
      hl.eventually (lt_mem_nhds hy.2)] with z hz hb hf
    exact ⟨hz,hb,hf⟩
  obtain ⟨z,hz,hb,hf⟩ := ev.exists
  have sub : Icc z b ⊆ Ioc a b := fun _ h => ⟨lt_of_lt_of_le hz h.1,h.2⟩
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' (le_of_lt hb) (hc.mono sub)
    (show y ∈ Icc (f b) (f z) from ⟨he.symm ▸ hy.1,le_of_lt hf⟩)
  exact hs (sub hx)

/-- All structural data needed from the analysis, without connectedness of
the full collection of branches. -/
structure Data (w : ℝ) (S : Set ℝ) : Prop where
  lower : S ⊆ Ioi w
  constant : Ioi 2 ⊆ S
  approx : ∀ m > w, ∃ y ∈ S, y < m
  branch : ∀ y ∈ S, y < 2 → Returns S y

theorem dichotomy {S : Set ℝ} {w : ℝ} (d : Data w S) {m : ℝ} :
    m ∈ S ↔ w < m ∧ (m ≠ 2 ∨ (2 : ℝ) ∈ S) := by
  constructor
  · intro h
    exact ⟨d.lower h, or_iff_not_imp_left.mpr (by simpa using fun e : m = 2 => e ▸ h)⟩
  rintro ⟨h,r⟩
  rcases lt_trichotomy m 2 with h' | rfl | h'
  · obtain ⟨y,hy,k⟩ := d.approx m h
    exact fill (d.branch y hy (k.trans h')) ⟨k.le,h'⟩
  · exact r.resolve_left (by simp)
  · exact d.constant h'

theorem scaled {S : Set ℝ} {w k : ℝ} (d : Data w S) (hw : w < 2)
    (miss : (2 : ℝ) ∉ S) (hk : 0 < k) :
    Ioi (k*w) \ ((fun t => k*t) '' S) = {2*k} := by
  ext x
  constructor
  · rintro ⟨h,ha⟩
    by_contra hx
    have e : x / k ≠ 2 := fun e => hx ((div_eq_iff hk.ne').mp e)
    exact ha ⟨x / k, (dichotomy d).mpr ⟨(lt_div_iff₀ hk).mpr
      (by rw [mul_comm]; exact h), Or.inl e⟩, mul_div_cancel₀ x hk.ne'⟩
  · rintro (rfl : x = 2 * k)
    refine ⟨show k*w < 2*k by rw [mul_comm 2]; gcongr, ?_⟩
    rintro ⟨y,hy,he⟩
    rw [mul_comm 2] at he
    exact miss (mul_left_cancel₀ hk.ne' he ▸ hy)


/-- In four dimensions r is the magnetic to electric quadratic ratio. -/
def mixed (r t : ℝ) := (t + r / t) / (1 + r)

theorem mixedDerivative {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 1024)
    (ht : 1 / 16 ≤ t) :
    HasDerivAt (mixed r) ((1 - r/t^2) / (1+r)) t ∧
      0 < (1 - r/t^2) / (1+r) ∧ (1 - r/t^2) / (1+r) ≤ 1 := by
  have hp : 0 < t := by linarith
  have a : 0 < 1 + r := by positivity
  refine ⟨?_,div_pos (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))) a,?_⟩
  · have d := hasDerivAt_id' t
    convert (d.add ((hasDerivAt_const t r).div d hp.ne')).div_const (1+r) using 1
    · rfl
    · ring
  · rw [div_le_iff₀ a]
    linarith [div_nonneg hr (sq_nonneg t)]

theorem mixedWell {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 1024) :
    mixed r (1 / 16) < (7/25)^2 := by
  unfold mixed
  rw [div_lt_iff₀ (by positivity)]
  linarith
end RotationFloorBranch
