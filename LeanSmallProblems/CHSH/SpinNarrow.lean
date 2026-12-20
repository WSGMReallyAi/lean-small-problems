module

public import LeanSmallProblems.CHSH.SpinDeficit

/-! # An angle-sensitive transfer bound by mixing squared-correlation tests -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Spin Error

universe u v l i j
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type j} {n : J → E} {η L b δ : ℝ} {z : E}

lemma interpolate {I : Type*} {o : J → I} {t y : J → ℝ}
    (unit : ∀ i, ⟪n i, n i⟫ = 1) (hz : ‖z‖ = 1)
    (cap : ∀ i, 1 / 2 ≤ ⟪n i, z⟫ ^ 2)
    (hy : Near 0 o n y) (hd : 0 ≤ δ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (bound : ∀ j, cut δ (t j) ^ 2 ≤ (1 - b) * y j ^ 2 + b * ⟪n j, z⟫ ^ 2) :
    Near δ o n t := by
  classical
  have norm : ‖embed E z‖ = 1 := by rw [LinearIsometry.norm_map, hz]
  have cover (i) : 1 / 2 ≤ ⟪embed E (n i), embed E z⟫ ^ 2 := by
    rw [LinearIsometry.inner_map_map]
    exact cap i
  have test := (weighted_uniform_iff unit le_rfl norm cover).mp hy
  apply (weighted_uniform_iff unit hd norm cover).mpr
  intro F μ pos frame mass
  have old : ∑ i : F, μ i * y i ^ 2 ≤ 1 := by
    have e (t : ℝ) : cut 0 t ^ 2 = t ^ 2 := by
      rw [cut, sub_zero, max_eq_left (abs_nonneg t), sq_abs]
    simpa only [e] using test F μ pos frame mass
  have axis : ∑ i : F, μ i * ⟪n i, z⟫ ^ 2 ≤ 1 := by
    simpa only [LinearIsometry.inner_map_map, norm, one_pow] using frame (embed E z)
  calc
    _ ≤ ∑ i : F, ((1 - b) * (μ i * y i ^ 2) + b * (μ i * ⟪n i, z⟫ ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (bound i) (pos i)).trans_eq (by ring)
    _ ≤ 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left old (sub_nonneg.mpr hb'),
        mul_le_mul_of_nonneg_left axis hb]

lemma transport (unit : ∀ i, ⟪n i, n i⟫ = 1) (hz : ‖z‖ = 1)
    (low : ∀ i, 1 - L ^ 2 ≤ ⟪n i, z⟫ ^ 2)
    (hl : 0 < L) (hl' : L ≤ 1 / 4) (he : 0 < η) (he' : 3 * η ≤ L)
    (app : Approximable n η) : Guarantee.{u,v,l,i} n (8 * η * L) := by
  let b := 3 * η / L
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_one hl).mpr he'
  have eq : b * L = 3 * η := div_mul_cancel₀ _ hl.ne'
  obtain ⟨m, um, ok, close⟩ := app
  obtain ⟨small, covered⟩ := Paper.region_iff.mp ok
  have mu (i) := Paper.inner_unit.mpr (um i)
  rintro K I f o _ ⟨H, g, sp, s, rfl⟩
  obtain ⟨Y, a, c, q, one, val⟩ := Global.compress_strategy mu small covered f o s
  have zero : Near 0 o (n ∘ f) (q.table (n ∘ f)) :=
    ⟨_, ⟨Y, a, c, q, one, rfl⟩, fun _ => by simp⟩
  apply interpolate (fun j => unit (f j)) hz
    (fun j => (show 1 / 2 ≤ 1 - L ^ 2 by nlinarith).trans (low (f j)))
    zero (by positivity) hb.le hb'
  intro j
  have ht := pow_le_pow_left₀ (abs_nonneg _) (s.abs_entry (n := n ∘ f)
    (fun i => unit (f i)) j) 2
  rw [sq_abs, one_pow] at ht
  have first := move_defect s (n ∘ f) (m ∘ f) j (unit _) (mu _) (close (f j)) hb hb'
  have second := move_defect q (m ∘ f) (n ∘ f) j (mu _) (unit _)
    (show ‖m (f j) - n (f j)‖ ≤ η by rw [norm_sub_rev]; exact close _) hb hb'
  rw [val] at second
  exact truncate (low (f j)) hl.le hl' ht hb hb' eq (combine ht hb hb' first second)

lemma scalar_cap (unit : ∀ i, ⟪n i, n i⟫ = 1) (hz : ‖z‖ = 1)
    (low : ∀ i, 1 - L ^ 2 ≤ ⟪n i, z⟫ ^ 2) :
    Guarantee.{u,v,l,i} n (L ^ 2) := by
  rintro K I f o _ ⟨H, g, sp, s, rfl⟩
  apply realize_center (fun j => unit (f j)) (sq_nonneg _)
  refine ⟨OnePoint.infty, embed E z, by rw [LinearIsometry.norm_map, hz], fun j => ?_⟩
  simp only [Function.comp_apply, LinearIsometry.inner_map_map, LinearIsometry.norm_map, hz,
    one_pow, sub_self, mul_zero, add_zero]
  have h := s.abs_entry (n := n ∘ f) (fun j => unit (f j)) j
  apply le_trans _ (sq_abs ⟪n (f j), z⟫).le
  apply pow_le_pow_left₀ (by unfold cut; positivity)
  unfold cut
  apply max_le _ (abs_nonneg _)
  by_cases e : 1 ≤ |⟪n (f j), z⟫|
  · nlinarith
  nlinarith [abs_nonneg ⟪n (f j), z⟫, low (f j), sq_abs ⟪n (f j), z⟫]

theorem narrow (unit : ∀ i, ⟪n i, n i⟫ = 1) (hz : ‖z‖ = 1)
    (low : ∀ i, 1 - L ^ 2 ≤ ⟪n i, z⟫ ^ 2) (hl : 0 ≤ L) :
    worst.{u,v,l,i,j} n ≤ 8 * distance n * L := by
  have best := (worst_optimum.{u,v,l,i,j} unit).2
  have base := (le_min_iff.mp (worst_le_dist.{u,v,l,i,j} unit)).2
  have pos : 0 ≤ distance n := (dist_glb unit).2 (fun _ h => h.1)
  have scal := best.2 ⟨sq_nonneg L, scalar_cap unit hz low⟩
  rcases hl.eq_or_lt with h | hl
  · rw [← h] at scal ⊢
    linarith
  by_cases big : 1 / 4 ≤ L
  · nlinarith
  rw [mul_right_comm, ← div_le_iff₀' (by positivity : 0 < 8 * L)]
  apply (dist_glb unit).2
  rintro η ⟨he, app⟩
  rw [div_le_iff₀' (by positivity : 0 < 8 * L), mul_right_comm]
  rcases he.eq_or_lt with h | he
  · have le := (dist_glb unit).1 ⟨h.le, app⟩
    rw [← h] at le ⊢
    linarith
  by_cases small : 3 * η ≤ L
  · exact best.2 ⟨by positivity, transport unit hz low hl (le_of_not_ge big) he small app⟩
  nlinarith

end CHSH.Quantum.Coherent
