module
public import LeanSmallProblems.BlackHoles.RotationExceptions

/-! # Analytic families with a transcendental first response -/
@[expose] public section
noncomputable section
namespace RotationAlgebraicSlice
open Set Filter Topology

abbrev Powers (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def sample {n : ℕ} (r : Powers n → ℝ) (u : ℝ → ℝ) :
    Matrix (Powers n) (Powers n) ℝ :=
  Matrix.of fun i j => r i ^ j.1.val * u (r i) ^ j.2.val

/-- A relation on a radial interval with degree at most n in each of r and u. -/
def Relation (R : Set ℝ) (n : ℕ) (u : ℝ → ℝ) :=
  ∃ c : Powers n → ℝ, c ≠ 0 ∧ ∀ x ∈ R,
    ∑ j : Powers n, x ^ j.1.val * u x ^ j.2.val * c j = 0

theorem singular {R : Set ℝ} {n : ℕ} {u : ℝ → ℝ} (h : Relation R n u)
    {r : Powers n → ℝ} (hr : ∀ i, r i ∈ R) : (sample r u).det = 0 := by
  obtain ⟨c,hc,he⟩ := h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨c,hc,funext fun i => he _ (hr i)⟩

theorem rescale {R : Set ℝ} {n : ℕ} {u : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (h : Relation R n (fun x => k * u x)) : Relation R n u := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨fun j => k ^ j.2.val * c j, ?_, fun x hx => ?_⟩
  · intro h0
    exact hc (funext fun j => (mul_eq_zero.mp (congrFun h0 j)).resolve_left (pow_ne_zero _ hk))
  · refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) (he x hx)
    rw [mul_pow]
    ring

variable {R U K : Set ℝ} {f : ℝ → ℝ → ℝ}

theorem finite_degree (hU : IsPreconnected U) (h0 : (0 : ℝ) ∈ U)
    (hk : IsCompact K) (hs : K ⊆ U)
    (ha : ∀ x ∈ R, AnalyticOnNhd ℝ (fun t => f t x) U)
    {n : ℕ} (r : Powers n → ℝ) (hr : ∀ i, r i ∈ R)
    (hw : (sample r (f 0)).det ≠ 0) :
    {t ∈ K | t ≠ 0 ∧ Relation R n (fun x => t * f t x)}.Finite := by
  let D := fun t => (sample r (f t)).det
  have hd : AnalyticOnNhd ℝ D U := by
    intro a ha'
    have he (i j : Powers n) : AnalyticAt ℝ (fun t => sample r (f t) i j) a :=
      analyticAt_const.mul ((ha (r i) (hr i) a ha').pow _)
    simp only [D, Matrix.det_apply']
    fun_prop
  by_contra hi
  obtain ⟨a,ha',hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hk (sep_subset _ _)
  have hfreq : ∃ᶠ t in 𝓝[≠] a, D t = 0 := by
    apply frequently_iff_forall_eventually_exists_and.mpr
    intro p hp
    obtain ⟨t, ⟨hne, _, ht, hrel⟩, hpt⟩ := frequently_iff_forall_eventually_exists_and.mp
      (accPt_iff_frequently.mp hacc) (eventually_nhdsWithin_iff.mp hp)
    exact ⟨t, singular (rescale ht hrel) hr, hpt hne⟩
  exact hw (hd.eqOn_zero_of_preconnected_of_frequently_eq_zero hU (hs ha') hfreq h0)

theorem countable (hU : IsPreconnected U) (h0 : (0 : ℝ) ∈ U)
    (hk : IsCompact K) (hs : K ⊆ U)
    (ha : ∀ x ∈ R, AnalyticOnNhd ℝ (fun t => f t x) U)
    (hw : ∀ n : ℕ, ∃ r : Powers n → ℝ, (∀ i, r i ∈ R) ∧ (sample r (f 0)).det ≠ 0) :
    {t ∈ K | t ≠ 0 ∧ ∃ n, Relation R n (fun x => t * f t x)}.Countable := by
  apply Set.Countable.mono (s₂ := ⋃ n, {t ∈ K | t ≠ 0 ∧ Relation R n (fun x => t * f t x)})
  · rintro t ⟨ht, hn, n, he⟩
    exact mem_iUnion.mpr ⟨n,ht,hn,he⟩
  · apply countable_iUnion
    intro n
    obtain ⟨r,hr,h⟩ := hw n
    exact (finite_degree hU h0 hk hs ha r hr h).countable

end RotationAlgebraicSlice
