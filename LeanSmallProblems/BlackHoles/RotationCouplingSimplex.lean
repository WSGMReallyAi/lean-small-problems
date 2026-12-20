module
public import LeanSmallProblems.BlackHoles.RotationGramLift

/-! # Rigidity of the common-profile Gram equations over an affine parameter family -/
@[expose] public section
noncomputable section
namespace RotationCouplingSimplex
open RotationGramLift
open scoped RealInnerProductSpace

variable {I K : Type*} [Fintype I] [Fintype K]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def blend (A : K → I → V) (t : K → ℝ) : I → V := fun i => mean (fun k => A k i) t

theorem swap (A : K → I → V) (t : K → ℝ) (p : I → ℝ) :
    mean (blend A t) p = mean (fun k => mean (A k) p) t := by
  simp only [blend, mean, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem mix_weights (a : I → V) (p : K → I → ℝ) (t : K → ℝ) :
    mean a (blend p t) = mean (fun k => mean a (p k)) t := by
  simp only [blend, mean, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem constant_mean {p : I → ℝ} (hp : ∑ i, p i = 1) {u : I → V} {v : V}
    (hu : ∀ i, u i = v) : mean u p = v := by
  simp_rw [mean, hu, ← Finset.sum_smul, hp, one_smul]

/-- The center may be tested at a different charge ratio from the vertices. -/
theorem rigid {A : K → I → V} {p q : I → ℝ} {s : ℝ} {c : K → ℝ}
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (hv : ∀ k, Test (A k) p s) (hm : Test (blend A c) q s) :
    ∀ k, mean (A k) p = mean (blend A c) q := by
  let v := mean (blend A c) q
  let w := fun k => mean (A k) p
  have cross : ∑ k, c k * ⟪w k, v⟫ = s := by
    have h := average hm hp
    rw [swap, mean, sum_inner] at h
    simp only [real_inner_smul_left] at h
    exact h
  have diff (k : K) : ‖w k - v‖ ^ 2 = 2 * s - 2 * ⟪w k, v⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v (w k), show ⟪w k, w k⟫ = s from average (hv k) hp,
      show ⟪v, v⟫ = s from average hm hq]
    ring
  have hz : ∑ k, c k * ‖w k - v‖ ^ 2 = 0 := by
    simp_rw [diff, mul_sub, show ∀ k, c k * (2 * ⟪w k, v⟫) = 2 * (c k * ⟪w k, v⟫) by
      intro; ring]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc, ← Finset.mul_sum, cross]
    ring
  intro k
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => mul_nonneg (hpos l).le (sq_nonneg ‖w l - v‖))).mp hz k (Finset.mem_univ k)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h).resolve_left (hpos k).ne')))

theorem extend {A : K → I → V} {p : I → ℝ} {s : ℝ} {v : V}
    (hm : ∀ k, mean (A k) p = v) (hr : ∀ k i, ⟪A k i, v⟫ = s)
    {t : K → ℝ} (ht : ∑ k, t k = 1) : Test (blend A t) p s := by
  rw [rows, swap, constant_mean ht hm]
  intro i
  simp only [blend, mean, sum_inner, real_inner_smul_left, hr, ← Finset.sum_mul, ht, one_mul]

theorem simplex {A : K → I → V} {p : I → ℝ} {s : ℝ} {c : K → ℝ}
    (hp : ∑ i, p i = 1) (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (hv : ∀ k, Test (A k) p s) (hm : Test (blend A c) p s)
    {t : K → ℝ} (ht : ∑ k, t k = 1) : Test (blend A t) p s := by
  have he := rigid hp hp hc hpos hv hm
  apply extend he _ ht
  intro k i
  rw [← he k]
  exact (rows _ _ _).mp (hv k) i

/-- A single missing entry can be recovered from a positive weighted mean. -/
theorem recover {c : K → ℝ} {z : K → V} {v : V} {k : K}
    (hc : ∑ l, c l = 1) (hk : 0 < c k) (hm : mean z c = v)
    (h : ∀ l, l ≠ k → z l = v) : z k = v := by
  have he : ∑ l, c l • (z l - v) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, one_smul]
    exact sub_eq_zero.mpr hm
  rw [Finset.sum_eq_single k] at he
  · exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hk.ne')
  · intro l _ hl
    rw [h l hl, sub_self, smul_zero]
  · simp

variable {L : Type*} [Fintype L]

omit [Fintype L] in
/-- The complete grid except for one vertex. Test the barycenter in its place. -/
theorem joint_means {A : K → I → V} {p : L → I → ℝ} {s : ℝ} {c : K → ℝ}
    (hp : ∀ l, ∑ i, p l i = 1) (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (k₀ : K) {l₀ l₁ : L} (hne : l₀ ≠ l₁)
    (hg : ∀ k l, (k ≠ k₀ ∨ l ≠ l₁) → Test (A k) (p l) s)
    (hm : Test (blend A c) (p l₁) s) :
    ∀ k l, mean (A k) (p l) = mean (blend A c) (p l₁) := by
  have hv (k : K) := hg k l₀ (.inr hne)
  let v := mean (blend A c) (p l₁)
  have he : ∀ k, mean (A k) (p l₀) = v := rigid (hp l₀) (hp l₁) hc hpos hv hm
  have known (k : K) (l : L) (h : k ≠ k₀ ∨ l ≠ l₁) : mean (A k) (p l) = v :=
    (unique_mean (hp l) (hp l₀) (hg k l h) (hv k)).2.trans (he k)
  have all (k : K) (l : L) : mean (A k) (p l) = v := by
    by_cases h : k ≠ k₀ ∨ l ≠ l₁
    · exact known k l h
    push Not at h
    obtain ⟨rfl,rfl⟩ := h
    exact recover (z := fun j => mean (A j) (p l)) (v := v) hc (hpos k)
      (swap A c (p l)).symm (fun j hj => known j l (.inl hj))
  exact all

theorem joint {A : K → I → V} {p : L → I → ℝ} {s : ℝ} {c : K → ℝ}
    (hp : ∀ l, ∑ i, p l i = 1) (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (k₀ : K) {l₀ l₁ : L} (hne : l₀ ≠ l₁)
    (hg : ∀ k l, (k ≠ k₀ ∨ l ≠ l₁) → Test (A k) (p l) s)
    (hm : Test (blend A c) (p l₁) s)
    {t : K → ℝ} (ht : ∑ k, t k = 1) {u : L → ℝ} (hu : ∑ l, u l = 1) :
    Test (blend A t) (blend p u) s := by
  have all := joint_means hp hc hpos k₀ hne hg hm
  apply extend (v := mean (blend A c) (p l₁)) _ _ ht
  · intro k
    rw [mix_weights, constant_mean hu (all k)]
  · intro k i
    rw [← all k l₀]
    exact (rows _ _ _).mp (hg k l₀ (.inr hne)) i

/-- An external row can belong to another profile. -/
theorem project {A : K → I → V} {p : I → ℝ} {v : V} {r : ℝ} {b : K → V}
    (he : ∀ k, mean (A k) p = v) (hb : ∀ k, ⟪b k, v⟫ = r)
    {t : K → ℝ} (ht : ∑ k, t k = 1) :
    ⟪mean b t, mean (blend A t) p⟫ = r := by
  rw [swap, constant_mean ht he]
  simp only [mean, sum_inner, real_inner_smul_left, hb, ← Finset.sum_mul, ht, one_mul]

theorem column {A : K → I → V} {p : L → I → ℝ} {s : ℝ} {c : K → ℝ}
    (hp : ∀ l, ∑ i, p l i = 1) (hc : ∑ k, c k = 1) (hpos : ∀ k, 0 < c k)
    (k₀ : K) {l₀ l₁ : L} (hne : l₀ ≠ l₁)
    (hg : ∀ k l, (k ≠ k₀ ∨ l ≠ l₁) → Test (A k) (p l) s)
    (hm : Test (blend A c) (p l₁) s)
    {b : K → V} {r : ℝ} (hb : ∀ k, ⟪b k, mean (A k) (p l₀)⟫ = r)
    {t : K → ℝ} (ht : ∑ k, t k = 1) {u : L → ℝ} (hu : ∑ l, u l = 1) :
    ⟪mean b t, mean (blend A t) (blend p u)⟫ = r := by
  have all := joint_means hp hc hpos k₀ hne hg hm
  apply project (v := mean (blend A c) (p l₁)) _ _ ht
  · intro k
    rw [mix_weights, constant_mean hu (all k)]
  · intro k
    rw [← all k l₀]
    exact hb k

end RotationCouplingSimplex
