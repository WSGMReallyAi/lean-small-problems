module

public import LeanSmallProblems.CHSH.CapMerge
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Algebra.Indicator

/-!
# Convexity of squared branch tables in a closed cap

The extra point of the compactified receiver set allows every receiver to
be scalar. The two owner budgets are merged by spending twice the smaller
budget on the cap center when the owners differ.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set OnePoint
namespace CHSH.Quantum.Cap

variable {J I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def flag (k : OnePoint I) (i : I) : ℝ :=
  ({(i : OnePoint I)} : Set (OnePoint I)).indicator (fun _ => 1) k

lemma flag_eq {k : OnePoint I} {i : I} (h : k = ↑i) : flag k i = 1 :=
  indicator_of_mem (mem_singleton_iff.mpr h) _

lemma flag_ne {k : OnePoint I} {i : I} (h : k ≠ ↑i) : flag k i = 0 :=
  indicator_of_notMem (fun e => h (mem_singleton_iff.mp e)) _

lemma flag_pos (k : OnePoint I) (i : I) : 0 ≤ flag k i := by
  by_cases h : k = ↑i
  · rw [flag_eq h]; norm_num
  · rw [flag_ne h]

lemma flag_cont [TopologicalSpace I] [DiscreteTopology I] (i : I) :
    Continuous (fun k : OnePoint I => flag k i) := by
  have hop : IsOpen ({(i : OnePoint I)} : Set (OnePoint I)) := by
    simpa using OnePoint.isOpenMap_coe _ (isOpen_discrete ({i} : Set I))
  exact IsClopen.continuous_indicator ⟨isClosed_singleton, hop⟩ continuous_const

def Fits (o : J → I) (n : J → E) (w : J → ℝ) : Prop :=
  ∃ (k : OnePoint I) (x : E), ‖x‖ ≤ 1 ∧
    ∀ j, w j ≤ ⟪n j, x⟫ ^ 2 + flag k (o j) * (1 - ‖x‖ ^ 2)

theorem fits_iff (o : J → I) (n : J → E) (t : J → ℝ) :
    Fits o n (fun j => t j ^ 2) ↔
      ∃ (k : OnePoint I) (x : E), Balance.Branch n (fun j => k = ↑(o j)) t x := by
  constructor
  · rintro ⟨k, x, hx, hw⟩
    refine ⟨k, x, hx, fun j hj => ?_, fun j hj => ?_⟩
    · have h := hw j
      rw [flag_eq hj] at h
      linarith
    · have h := hw j
      rw [flag_ne hj, zero_mul, add_zero] at h
      exact sq_le_sq.mp h
  rintro ⟨k, x, hx, ha, hb⟩
  refine ⟨k, x, hx, fun j => ?_⟩
  by_cases h : k = ↑(o j)
  · rw [flag_eq h]
    linarith [ha j h]
  rw [flag_ne h, zero_mul, add_zero]
  exact sq_le_sq.mpr (hb j h)

lemma charge (k l : OnePoint I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ (m : OnePoint I) (c d : ℝ), 0 ≤ c ∧ 0 ≤ d ∧ c + d = a + b ∧
      ∀ i, flag k i * a + flag l i * b ≤ flag m i * c + d / 2 := by
  by_cases e : k = l
  · subst l
    exact ⟨k, a + b, 0, by positivity, le_rfl, by ring, fun i => by simp [mul_add]⟩
  have step (k l : OnePoint I) (a b : ℝ) (ne : k ≠ l) (p : 0 ≤ b) (i : I) :
      flag k i * a + flag l i * b ≤ flag k i * (a - b) + 2 * b / 2 := by
    by_cases g : k = ↑i
    · rw [flag_eq g, flag_ne (show l ≠ ↑i from fun f => ne (g.trans f.symm))]
      linarith
    rw [flag_ne g]
    by_cases f : l = ↑i
    · rw [flag_eq f]; linarith
    rw [flag_ne f]
    linarith
  rcases le_total b a with h | h
  · exact ⟨k, a - b, 2 * b, sub_nonneg.mpr h, by positivity, by ring, step k l a b e hb⟩
  exact ⟨l, b - a, 2 * a, sub_nonneg.mpr h, by positivity, by ring,
    fun i => by rw [add_comm]; exact step l k b a (Ne.symm e) ha i⟩

variable [FiniteDimensional ℝ E]

lemma fits_closed (o : J → I) (n : J → E) : IsClosed {w | Fits o n w} := by
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let K := Metric.closedBall (0 : E) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f := fun p : OnePoint I × K => fun j =>
    ⟪n j, p.2.val⟫ ^ 2 + flag p.1 (o j) * (1 - ‖p.2.val‖ ^ 2)
  have hc (j : J) : Continuous fun p => f p j := by
    have h : Continuous (fun p : OnePoint I × K => p.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((continuous_const.inner h).pow 2).add (((flag_cont (o j)).comp continuous_fst).mul
      (continuous_const.sub (h.norm.pow 2)))
  simpa only [Fits, f, Prod.exists, Subtype.exists, K, Metric.mem_closedBall, dist_zero_right,
    exists_prop] using closed_down f hc

theorem fits_convex [Finite J] (o : J → I) (n : J → E) (acute : ∀ i j, 0 ≤ ⟪n i, n j⟫)
    {z : E} (hz : ‖z‖ = 1) (fit : ∀ i, 1 / 2 ≤ ⟪n i, z⟫ ^ 2) :
    Convex ℝ {w | Fits o n w} := by
  rintro u ⟨k, x, hx, hu⟩ v ⟨l, y, hy, hv⟩ a b ha hb e
  have px : 0 ≤ a * (1 - ‖x‖^2) :=
    mul_nonneg ha (by nlinarith [norm_nonneg x])
  have py : 0 ≤ b * (1 - ‖y‖^2) :=
    mul_nonneg hb (by nlinarith [norm_nonneg y])
  obtain ⟨m, c, d, pc, pd, eq, le⟩ := charge k l px py
  obtain ⟨q, hq, g⟩ := merge n acute (√a • x) (√b • y)
  obtain ⟨r, hr, h⟩ := merge n acute q (√d • z)
  simp only [norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb,
    Real.sq_sqrt pd, hz] at hq hr
  have budget : c ≤ 1 - ‖r‖ ^ 2 := by linarith
  refine ⟨m, r, by nlinarith, fun i => ?_⟩
  have g' := g i
  have h' := h i
  simp only [real_inner_smul_right, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb,
    Real.sq_sqrt pd] at g' h'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hu i) ha, mul_le_mul_of_nonneg_left (hv i) hb,
    g', h', le (o i), mul_le_mul_of_nonneg_left (fit i) pd,
    mul_le_mul_of_nonneg_left budget (flag_pos m (o i))]

end CHSH.Quantum.Cap
