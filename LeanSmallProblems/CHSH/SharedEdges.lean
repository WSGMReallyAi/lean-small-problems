module
public import LeanSmallProblems.CHSH.SharedBins
public import Mathlib.Analysis.Convex.KreinMilman

/-! # Weighted hyperedges and exact repair for a compact prediction region

Coordinates forced to zero are deleted. A point positive in every remaining
coordinate bounds the antiblocker. Separation is on the full lower extension.
-/
@[expose] public section
noncomputable section
open Finset Set
open scoped Pointwise
namespace CHSH.Quantum.Shared.Edges

variable {I : Type*} [Fintype I]

def val (u x : I → ℝ) : ℝ := ∑ i, u i * x i

def polar (K : Set (I → ℝ)) : Set (I → ℝ) :=
  {u | 0 ≤ u ∧ ∀ x ∈ K, val u x ≤ 1}

lemma val_cont (x : I → ℝ) : Continuous (fun u => val u x) := by
  unfold val
  fun_prop

lemma half (x : I → ℝ) : Convex ℝ {u | val u x ≤ 1} := by
  intro u hu v hv a b ha hb hab
  change a • u + b • v ∈ _
  change val u x ≤ 1 at hu
  change val v x ≤ 1 at hv
  have add : val (a • u + b • v) x = a * val u x + b * val v x := by
    simp only [val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, mul_sum]
  change val _ _ ≤ _
  rw [add]
  nlinarith

lemma polar_eq (K : Set (I → ℝ)) :
    polar K = Set.Ici 0 ∩ ⋂ x ∈ K, {u | val u x ≤ 1} := by
  ext u
  simp [polar]

lemma polar_convex (K : Set (I → ℝ)) : Convex ℝ (polar K) := by
  rw [polar_eq]
  exact (convex_Ici _).inter (convex_iInter fun x => convex_iInter fun _ => half x)

variable {K : Set (I → ℝ)}

theorem polar_compact {z : I → ℝ} (hz : z ∈ K) (pos : ∀ i, 0 < z i) :
    IsCompact (polar K) := by
  have cl : IsClosed (polar K) := by
    rw [polar_eq]
    exact isClosed_Ici.inter (isClosed_biInter fun x _ => isClosed_le (val_cont x) continuous_const)
  refine (isCompact_Icc (a := 0) (b := fun i => 1 / z i)).of_isClosed_subset cl ?_
  intro u hu
  refine ⟨hu.1, fun i => (le_div_iff₀ (pos i)).mpr ?_⟩
  exact (single_le_sum (f := fun j => u j * z j)
    (fun j _ => mul_nonneg (hu.1 j) (pos j).le) (mem_univ i)).trans (hu.2 z hz)

theorem by_extremes {z : I → ℝ} (hz : z ∈ K) (pos : ∀ i, 0 < z i) (x : I → ℝ) :
    (∀ u ∈ (polar K).extremePoints ℝ, val u x ≤ 1) ↔ ∀ u ∈ polar K, val u x ≤ 1 := by
  constructor
  · intro h
    have sub : (polar K).extremePoints ℝ ⊆ {u | val u x ≤ 1} := fun _ hu => h _ hu
    have ext := closure_minimal (convexHull_min sub (half x))
      (isClosed_le (val_cont x) continuous_const)
    rw [closure_convexHull_extremePoints (polar_compact hz pos) (polar_convex K)] at ext
    exact fun _ hu => ext hu
  · exact fun h u hu => h u (extremePoints_subset hu)

def Down (K : Set (I → ℝ)) := ∀ x ∈ K, ∀ y : I → ℝ, 0 ≤ y → y ≤ x → y ∈ K

lemma as_sum [DecidableEq I] (f : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    val (fun i => f (Pi.single i 1)) x = f x := by
  calc
    _ = ∑ i, f (Pi.single i (x i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [← map_sum, univ_sum_single]

theorem characterize (hc : IsCompact K) (hv : Convex ℝ K) (hd : Down K)
    {z : I → ℝ} (hz : z ∈ K) (pos : ∀ i, 0 < z i) {x : I → ℝ} (hx : 0 ≤ x) :
    x ∈ K ↔ ∀ u ∈ (polar K).extremePoints ℝ, val u x ≤ 1 := by
  classical
  rw [by_extremes hz pos]
  refine ⟨fun h _ hu => hu.2 _ h, fun h => ?_⟩
  by_contra bad
  have zero : (0 : I → ℝ) ∈ K := hd z hz _ le_rfl (fun i => (pos i).le)
  let D := K + Set.Iic (0 : I → ℝ)
  have hx' : x ∉ D := by
    rintro ⟨y,hy,r,hr,e⟩
    exact bad (hd y hy x hx (e ▸ add_le_of_nonpos_right hr))
  have closed : IsClosed D := isClosed_Iic.add_left_of_isCompact hc
  obtain ⟨f,b,low,high⟩ := geometric_hahn_banach_closed_point
    (hv.add (convex_Iic _)) closed hx'
  have inc : K ⊆ D := fun y hy => ⟨y,hy,0,Set.mem_Iic.mpr le_rfl,add_zero _⟩
  have bp : 0 < b := by simpa using low _ (inc zero)
  let u := fun i => f (Pi.single i 1)
  have nn : 0 ≤ u := by
    intro i
    change 0 ≤ f _
    by_contra! hn
    let t := b / (-u i)
    have tp : 0 < t := div_pos bp (neg_pos.mpr hn)
    have hneg : t • (-Pi.single i 1 : I → ℝ) ≤ 0 :=
      smul_nonpos_of_nonneg_of_nonpos tp.le (neg_nonpos.mpr (Pi.single_nonneg.mpr zero_le_one))
    have l := low _ (show t • (-Pi.single i 1 : I → ℝ) ∈ D from
      ⟨0,zero,_,hneg,zero_add _⟩)
    rw [map_smul, map_neg, smul_eq_mul] at l
    exact (div_mul_cancel₀ b (neg_pos.mpr hn).ne').not_lt l
  have scale (y : I → ℝ) : val (b⁻¹ • u) y = b⁻¹ * f y := by
    rw [← as_sum f y]
    simp [val, u, mul_sum, mul_assoc]
  have mem : b⁻¹ • u ∈ polar K := by
    refine ⟨smul_nonneg (by positivity) nn, fun y hy => ?_⟩
    rw [scale, inv_mul_le_iff₀ bp, mul_one]
    exact (low _ (inc hy)).le
  have fail := h _ mem
  rw [scale, inv_mul_le_iff₀ bp, mul_one] at fail
  exact high.not_ge fail

def Raised (K : Set (I → ℝ)) (p : ℝ) (t : I → ℝ) :=
  ∃ y ∈ K, ∀ i, t i ≤ (1 - p) * y i + p

def trim (p : ℝ) (t : I → ℝ) (i : I) := max 0 (t i - p) / (1 - p)

omit [Fintype I] in
theorem raised_iff (hd : Down K) (hn : ∀ y ∈ K, 0 ≤ y) (p : ℝ) (hp : p < 1) (t : I → ℝ) :
    Raised K p t ↔ trim p t ∈ K := by
  constructor
  · rintro ⟨y,hy,le⟩
    have nn : 0 ≤ y := hn y hy
    have h1 := sub_pos.mpr hp
    refine hd y hy _ (fun i => div_nonneg (le_max_left _ _) h1.le) fun i => ?_
    exact (div_le_iff₀ h1).mpr (max_le (mul_nonneg (nn i) h1.le) (by linarith [le i]))
  · intro h
    refine ⟨_,h,fun i => ?_⟩
    unfold trim
    rw [mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
    linarith [le_max_right (0 : ℝ) (t i - p)]

theorem repair (hc : IsCompact K) (hv : Convex ℝ K) (hd : Down K)
    (hn : ∀ y ∈ K, 0 ≤ y) {z : I → ℝ} (hz : z ∈ K) (pos : ∀ i, 0 < z i)
    {p : ℝ} (hp : p < 1) (t : I → ℝ) :
    Raised K p t ↔ ∀ u ∈ (polar K).extremePoints ℝ,
      ∑ i, u i * max 0 (t i - p) ≤ 1 - p := by
  have h1 := sub_pos.mpr hp
  have nn : 0 ≤ trim p t := fun _ => div_nonneg (le_max_left _ _) h1.le
  rw [raised_iff hd hn p hp, characterize hc hv hd hz pos nn]
  simp only [val, trim, ← mul_div_assoc, ← sum_div, div_le_iff₀ h1, one_mul]

end CHSH.Quantum.Shared.Edges
