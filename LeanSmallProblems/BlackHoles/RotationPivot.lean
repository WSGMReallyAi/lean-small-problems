module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # A signed square-root test for weighted simplex charge maps -/
@[expose] public section
noncomputable section
namespace RotationPivot
open Set Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def avg (p v : ι → ℝ) : ℝ := ∑ i, p i * v i
def center (p v : ι → ℝ) (i : ι) := v i - avg p v
def path (k : ι) (e y : ι → ℝ) (t : ℝ) (i : ι) :=
  if i = k then t else e i * √(t ^ 2 + (y i - y k))

variable {p e y : ι → ℝ} {k : ι}

omit [DecidableEq ι] in
theorem centered (hp : ∑ i, p i = 1) (v : ι → ℝ) : avg p (center p v) = 0 := by
  unfold center avg
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, sub_self]

omit [Fintype ι] in
theorem path_continuous (k : ι) (e y : ι → ℝ) : Continuous (path k e y) := by
  apply continuous_pi
  intro i
  by_cases h : i = k
  · simp only [path, h, ite_true]
    exact continuous_id
  simp only [path, ite_eq_right h]
  exact continuous_const.mul ((continuous_id.pow 2).add continuous_const).sqrt

omit [Fintype ι] in
theorem path_sq (hk : ∀ i, y k ≤ y i) (he : ∀ i ≠ k, e i ^ 2 = 1)
    (t : ℝ) (i : ι) : path k e y t i ^ 2 = t ^ 2 + (y i - y k) := by
  by_cases hi : i = k
  · simp [path, hi]
  rw [path, ite_eq_right hi, mul_pow, he i hi, one_mul, Real.sq_sqrt]
  exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr (hk i))

/-- A single scalar IVT suffices, even if the minimum of y is tied. -/
theorem lift (hp : ∑ i, p i = 1) (hy : avg p y = 0)
    (hk : ∀ i, y k ≤ y i) (he : ∀ i ≠ k, e i ^ 2 = 1)
    (U : (ι → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-r) r))
    (hid : ∀ t, f t = avg p (path k e y t) - U (center p (path k e y t)))
    (hl : f (-r) ≤ 0) (hu : 0 ≤ f r) :
    ∃ t ∈ Icc (-r) r, ∃ x : ι → ℝ, x = center p (path k e y t) ∧
      avg p x = 0 ∧ center p (fun i => (x i + U x) ^ 2) = y := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (show -r ≤ r by linarith) hf
    (show 0 ∈ Icc (f (-r)) (f r) from ⟨hl, hu⟩)
  rw [hid] at hz
  refine ⟨t, ht, _, rfl, centered hp _, ?_⟩
  rw [← sub_eq_zero.mp hz]
  have hs (i : ι) : (center p (path k e y t) i + avg p (path k e y t)) ^ 2 =
      y i + (t ^ 2 - y k) := by
    rw [center, sub_add_cancel, path_sq hk he]; ring
  simp_rw [hs]
  have ha : avg p (fun i => y i + (t ^ 2 - y k)) = t ^ 2 - y k := by
    unfold avg at *
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp, hy, zero_add, one_mul]
  funext i
  rw [center, ha, add_sub_cancel_right]

/-- At a tie the common shift is strictly positive. -/
theorem bracket {w a r u v : ℝ} (_hw : 0 < w) (ha : 0 ≤ a) (hb : a ≤ w)
    (hr : 0 < r) (hu : u < r * w)
    (hv : a < w → -v < r * (w - a)) (ht : a = w → 0 < v) :
    r * (a - w) - v < 0 ∧ 0 < r * (a + w) - u := by
  constructor
  · rcases hb.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero]; linarith [ht h]
    linarith [hv h]
  linarith [mul_nonneg hr.le ha]

omit [DecidableEq ι] in
/-- When k is not pivotal, one smaller coordinate cannot be realized
with a shift that is little-o of the common magnitude. -/
theorem blocked {gap c : ℝ} (hc : 0 < c) (hw : 0 ≤ p k)
    (hgap : ∀ z : ι → ℝ, z k = 0 → (∀ i ≠ k, z i ^ 2 = 1) →
      p k + gap ≤ |avg p z|)
    (v : ι → ℝ) (hv : ∀ i ≠ k, v i ^ 2 = c ^ 2)
    (hk : |v k| ≤ c) (hs : |avg p v| < gap * c) : False := by
  classical
  let z := fun i => if i = k then (0 : ℝ) else v i / c
  have he (i) (hi : i ≠ k) : z i ^ 2 = 1 := by
    simp [z, hi, div_pow, hv i hi, hc.ne']
  have hb := hgap z (by simp [z]) he
  have hz : avg p z * c = avg p v - p k * v k := by
    have h (i) : p i * z i * c = p i * v i - (if i = k then p i * v i else 0) := by
      by_cases hi : i = k
      · simp [hi, z]
      simp only [z, ite_eq_right hi, sub_zero]
      field_simp
    unfold avg
    rw [sum_mul]
    simp_rw [h]
    rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
  have hb' := mul_le_mul_of_nonneg_right hb hc.le
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, hz] at hb'
  have h := abs_sub (avg p v) (p k * v k)
  rw [abs_mul, abs_of_nonneg hw] at h
  linarith [mul_le_mul_of_nonneg_left hk hw]

omit [Fintype ι] [DecidableEq ι] in
def pivotal (p : ι → ℝ) (i : ι) : Prop :=
  ∃ S : Finset ι, i ∉ S ∧ (∑ j ∈ S, p j) ≤ 1 / 2 ∧
    1 / 2 ≤ (∑ j ∈ S, p j) + p i

omit [Fintype ι] [DecidableEq ι] in
theorem monotone {i j : ι} (h : pivotal p i) (hw : p i ≤ p j) : pivotal p j := by
  classical
  obtain ⟨S, hi, hl, hr⟩ := h
  by_cases hj : j ∈ S
  · have ha : i ∉ S.erase j := fun hm => hi (Finset.mem_erase.mp hm).2
    have he : i ≠ j := by rintro rfl; exact hi hj
    refine ⟨insert i (S.erase j), by simp [Ne.symm he], ?_, ?_⟩ <;>
      rw [Finset.sum_insert ha, Finset.sum_erase_eq_sub hj] <;> linarith
  exact ⟨S, hj, hl, by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
theorem smallest (h : ∀ j, p k ≤ p j) :
    pivotal p k ↔ ∀ j, pivotal p j :=
  ⟨fun hk j => monotone hk (h j), fun ha => ha k⟩

omit [DecidableEq ι] in
theorem witness (ht : ∑ j, p j = 1) (h : pivotal p k) :
    ∃ z : ι → ℝ, z k = 0 ∧ (∀ i ≠ k, z i ^ 2 = 1) ∧ |avg p z| ≤ p k := by
  classical
  obtain ⟨S, hk, hl, hr⟩ := h
  let z := fun i => if i = k then (0 : ℝ) else if i ∈ S then 1 else -1
  refine ⟨z, by simp [z], ?_, ?_⟩
  · intro i hi
    by_cases h : i ∈ S <;> simp [z, h, hi]
  have he (i : ι) : p i * z i = 2 * (if i ∈ S then p i else 0) -
      p i + (if i = k then p i else 0) := by
    by_cases hi : i = k
    · simp [hi, hk, z]
    by_cases h : i ∈ S <;> simp [hi, h, z]
    ring
  unfold avg
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_mem, Finset.univ_inter, ht,
    sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq ι] in
/-- Projecting a common completed square removes its constant term. -/
theorem projection (ht : ∑ i, p i = 1) (v : ι → ℝ) (c a : ℝ) :
    center p (fun i => c + a * v i ^ 2) =
      fun i => a * center p (fun j => (center p v j + avg p v) ^ 2) i := by
  have he (i) : p i * (c + a * v i ^ 2) = p i * c + a * (p i * v i ^ 2) := by ring
  funext i
  simp only [center, sub_add_cancel, avg, he, sum_add_distrib, ← sum_mul, ← mul_sum, ht]
  ring

omit [DecidableEq ι] in
theorem pivotal_of_signs (ht : ∑ j, p j = 1) {z : ι → ℝ} (hk : z k = 0)
    (hz : ∀ i ≠ k, z i ^ 2 = 1) (hh : |avg p z| ≤ p k) : pivotal p k := by
  classical
  let S := Finset.univ.filter (fun i => z i = 1)
  have he (i : ι) : p i * z i = 2 * (if i ∈ S then p i else 0) -
      p i + (if i = k then p i else 0) := by
    by_cases hi : i = k
    · simp [S, hi, hk]
    have neg : (-1 : ℝ) ≠ 1 := by linarith
    rcases sq_eq_one_iff.mp (hz i hi) with hp | hp <;> simp [S, hp, hi, neg]
    ring
  unfold avg at hh
  simp_rw [he] at hh
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_mem, Finset.univ_inter, ht,
    sum_ite_eq', ite_eq_left (Finset.mem_univ k), abs_le] at hh
  exact ⟨S, by simp [S, hk], by linarith, by linarith⟩

/-- Perturbation of the square-root path at its two endpoints. -/
theorem endpoint {R d : ℝ} (hr : 0 < R) (hd : 0 ≤ d) :
    0 ≤ √(R ^ 2 + d) - R ∧ (√(R ^ 2 + d) - R) * (2 * R) ≤ d := by
  have he := Real.sq_sqrt (show 0 ≤ R ^ 2 + d by positivity)
  have hn := Real.sqrt_nonneg (R ^ 2 + d)
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (√(R ^ 2 + d) - R)]

/-- At a tie, the difference of squares costs a third power of the radius. -/
theorem tie_loss {w c b K : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hbc : b ≤ c)
    (h : w * (c - b) ≤ K * c ^ 2) :
    w * (c ^ 2 - b ^ 2) ≤ 2 * K * c ^ 3 := by
  calc
    _ = w * (c - b) * (c + b) := by ring
    _ ≤ w * (c - b) * (2 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hw (sub_nonneg.mpr hbc))
    _ ≤ K * c ^ 2 * (2 * c) := mul_le_mul_of_nonneg_right h (by linarith)
    _ = _ := by ring

end RotationPivot
