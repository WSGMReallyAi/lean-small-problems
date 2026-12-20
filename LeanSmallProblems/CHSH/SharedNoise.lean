module

public import LeanSmallProblems.CHSH.SharedParity
public import Mathlib.Analysis.Convex.Join

/-! # The noisy full-law problem with a budget on eligible receivers

The list is fixed before the functional is chosen. The support test only
uses individual atoms and an operator norm on the sup-norm table space.
-/
@[expose] public section
noncomputable section
open Set Metric
open scoped Pointwise
namespace CHSH.Quantum.Shared.Noise
open Parity

section Support
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma join_compact {s t : Set V} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  let g : (V × V) × ℝ → V := fun z => (1-z.2) • z.1.1 + z.2 • z.1.2
  have eq : convexJoin ℝ s t = g '' ((s ×ˢ t) ×ˢ Icc (0:ℝ) 1) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      rw [segment_eq_image] at h
      obtain ⟨r,hr,rfl⟩ := h
      exact ⟨((x,y),r),⟨⟨hx,hy⟩,hr⟩,rfl⟩
    · rintro ⟨⟨⟨x,y⟩,r⟩,⟨⟨hx,hy⟩,hr⟩,rfl⟩
      refine ⟨x,hx,y,hy,?_⟩
      rw [segment_eq_image]
      exact ⟨r,hr,rfl⟩
  rw [eq]
  exact ((hs.prod ht).prod isCompact_Icc).image (by unfold g; fun_prop)

lemma compact_family {ι : Type*} [Finite ι] (s : ι → Set V)
    (hs : ∀ i, IsCompact (s i)) (hc : ∀ i, Convex ℝ (s i)) :
    IsCompact (convexHull ℝ (⋃ i, s i)) := by
  classical
  suffices h : ∀ u : Set ι, u.Finite → IsCompact (convexHull ℝ (⋃ i ∈ u, s i)) by
    simpa using h univ (finite_univ)
  intro u hu
  induction u, hu using Set.Finite.induction_on with
  | empty => simp
  | @insert i u _ _ ih =>
    rw [Set.biUnion_insert]
    rcases (s i).eq_empty_or_nonempty with h|h
    · simpa [h] using ih
    rcases (⋃ j ∈ u, s j).eq_empty_or_nonempty with ht|ht
    · rw [ht, union_empty, (hc i).convexHull_eq]
      exact hs i
    rw [convexHull_union h ht, (hc i).convexHull_eq]
    exact join_compact (hs i) ih

lemma ball_bound {f : V →L[ℝ] ℝ} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ v ∈ closedBall (0 : V) r, f v ≤ c) : r * ‖f‖ ≤ c := by
  have hc : 0 ≤ c := by simpa using h 0 (mem_closedBall_self hr)
  rcases hr.eq_or_lt with e|hp
  · simpa [← e]
  rw [← le_div_iff₀' hp]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  have u (w : V) (hw : ‖w‖ = 1) : f w ≤ c/r := by
    rw [le_div_iff₀' hp]
    simpa using h (r • w) (by simp [mem_closedBall, norm_smul, hw, abs_of_pos hp])
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by simpa using neg_le_neg (u (-v) (by simpa)), u v hv⟩

theorem support_iff [FiniteDimensional ℝ V] {S : Set V} (hc : IsCompact (convexHull ℝ S))
    {z : V} {r : ℝ} (hr : 0 ≤ r) :
    (∃ w ∈ convexHull ℝ S, ‖z - w‖ ≤ r) ↔
      ∀ (f : V →L[ℝ] ℝ) (c : ℝ), (∀ u ∈ S, f u ≤ c) → f z ≤ c + r * ‖f‖ := by
  constructor
  · rintro ⟨w,hw,h⟩ f c hf
    have h1 : f w ≤ c :=
      convexHull_min (t := {v | f v ≤ c}) (fun v hv => hf v hv)
        (convex_halfSpace_le f.toLinearMap.isLinear c) hw
    have h2 := (f.le_opNorm (z-w)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg f))
    rw [Real.norm_eq_abs, map_sub, abs_le] at h2
    linarith
  · intro H
    by_contra he
    have hz : z ∉ convexHull ℝ S + closedBall 0 r := by
      rintro ⟨w,hw,v,hv,rfl⟩
      exact he ⟨w,hw,by simpa [mem_closedBall] using hv⟩
    obtain ⟨f,b,hb,hl⟩ := geometric_hahn_banach_closed_point
      ((convex_convexHull ℝ S).add (convex_closedBall 0 r))
      (hc.add (isCompact_closedBall 0 r)).isClosed hz
    apply hl.not_ge
    suffices h : ∀ u ∈ S, f u ≤ b - r * ‖f‖ by linarith [H f _ h]
    intro u hu
    rw [le_sub_comm]
    apply ball_bound hr
    intro v hv
    have h := hb (u+v) ⟨u,subset_convexHull ℝ S hu,v,hv,rfl⟩
    rw [map_add] at h
    linarith

end Support

variable {J Y E : Type*} [Fintype J] [DecidableEq J] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def branchMap (k : J) (d : J → Y → Bool) : (Y → E) →ₗ[ℝ] Table J Y E where
  toFun := atom k d
  map_add' u v := by ext s; simp [atom, smul_add]
  map_smul' t u := by funext s; exact smul_comm _ t (u (s k))

variable [FiniteDimensional ℝ E] {D : Set J} {T : Table J Y E} {δ : ℝ}

omit [Fintype Y] in
theorem compact_K [Finite Y] (D : Set J) : IsCompact (K D : Set (Table J Y E)) := by
  classical
  let := Fintype.ofFinite Y
  let s := fun i : D × (J → Y → Bool) =>
    branchMap i.1.val i.2 '' closedBall (0 : Y → E) 1
  have eq : (K D : Set (Table J Y E)) = convexHull ℝ (⋃ i, s i) := by
    unfold K
    congr 1
    ext Z
    simp only [mem_ofPred, mem_iUnion, s, mem_image, mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one]
    constructor
    · rintro ⟨k,hk,d,u,hu,rfl⟩
      exact ⟨(⟨k,hk⟩,d),u,hu,rfl⟩
    · rintro ⟨⟨k,d⟩,u,hu,rfl⟩
      exact ⟨k.val,k.property,d,u,hu,rfl⟩
  rw [eq]
  exact compact_family s (fun i => (isCompact_closedBall _ _).image
    (branchMap (E := E) i.1.val i.2).continuous_of_finiteDimensional)
    (fun i => (convex_closedBall _ _).linear_image _)

/-- A single comparison law works for every setting. -/
def Works (D : Set J) (T : Table J Y E) (t δ : ℝ) :=
  ∃ P ∈ Physical D, ∀ s x, ‖x‖ = 1 →
    Parity.dist (target (t • T) s x) (P s x) ≤ δ

/-- A dual price must majorize every allowed branch. -/
def Prices (D : Set J) (f : Table J Y E →L[ℝ] ℝ) (c : ℝ) :=
  ∀ k ∈ D, ∀ (d : J → Y → Bool) (u : Y → E), (∀ y, ‖u y‖ ≤ 1) →
    f (atom k d u) ≤ c

variable [Nonempty Y]

theorem noisy_iff (t : ℝ) (hδ : 0 ≤ δ) :
    Works D T t δ ↔ ∀ (f : Table J Y E →L[ℝ] ℝ) (c : ℝ), Prices D f c →
      t * f T ≤ c + 2*δ * ‖f‖ := by
  rw [Works, physical_fits_iff hδ]
  have hd : 0 ≤ 2*δ := by positivity
  have eq (W : Table J Y E) :
      (∀ s, ‖(t • T) s - W s‖ ≤ 2*δ) ↔ ‖t • T - W‖ ≤ 2*δ :=
    (pi_norm_le_iff_of_nonneg hd).symm
  simp_rw [eq]
  refine (support_iff (V := Table J Y E) (z := t • T) (compact_K D) hd).trans ?_
  constructor
  · intro h f c hc
    rw [← smul_eq_mul, ← map_smul]
    apply h f c
    rintro _ ⟨k,hk,d,u,hu,rfl⟩
    exact hc k hk d u hu
  · intro h f c hc
    rw [map_smul, smul_eq_mul]
    exact h f c fun k hk d u hu => hc _ ⟨k,hk,d,u,hu,rfl⟩

/-- The list may depend on the target and tolerance but not on the dual test. -/
theorem budget_iff (t : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    (∃ D : Set J, D.Nonempty ∧ D.ncard ≤ n ∧ Works D T t δ) ↔
    ∃ D : Set J, D.Nonempty ∧ D.ncard ≤ n ∧
      ∀ (f : Table J Y E →L[ℝ] ℝ) (c : ℝ), Prices D f c → t * f T ≤ c + 2*δ * ‖f‖ := by
  simp_rw [noisy_iff t hδ]

omit [Fintype Y] in
theorem threshold_iff [Finite Y] (t : ℝ) :
    Works D T t 0 ↔ ∀ (f : Table J Y E →L[ℝ] ℝ) (c : ℝ), Prices D f c → t * f T ≤ c := by
  let := Fintype.ofFinite Y
  simp [noisy_iff t le_rfl]

omit [Fintype Y] in
theorem interpolate [Finite Y] {t u r s p q : ℝ} (h : Works D T t r) (g : Works D T u s)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p + q = 1) :
    Works D T (p*t+q*u) (p*r+q*s) := by
  let := Fintype.ofFinite Y
  rw [noisy_iff _ (by positivity)]
  intro f c hc
  have h1 := mul_le_mul_of_nonneg_left ((noisy_iff t hr).mp h f c hc) hp
  have h2 := mul_le_mul_of_nonneg_left ((noisy_iff u hs).mp g f c hc) hq
  linarith [congrArg (fun a => a*c) he]

end CHSH.Quantum.Shared.Noise
