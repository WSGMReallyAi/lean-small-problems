module
public import LeanSmallProblems.CalibrationBounds

/-!
# Attainability and the linear program for approximate calibration

An upper-bound equivalence, valid also for unbounded programs. No choice of
a real-valued supremum for the empty or unbounded case is needed.
-/

@[expose] public section
noncomputable section
namespace Calibration

variable {b : Base}

/-- Aggregating identical scores cannot increase the sum of absolute defects. -/
theorem Law.raw_bound (L : Law b) :
    L.gap ≤ ∑ i, |(1 - b.m) * (L.n i * L.s i) - b.m * (L.p i * (1 - L.s i))| := by
  unfold gap
  simp_rw [Law.residual_sum]
  refine (Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ (L.bin q)).trans ?_
  unfold Law.bin scores
  rw [Finset.sum_fiberwise_of_maps_to (g := L.s) (fun i hi => Finset.mem_image_of_mem L.s hi)]

/-- Report q on a common fraction t of each class. Endpoints may coincide. -/
def report (b : Base) (t q : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : Law b where
  size := 3
  s i := if i = 0 then q else if i = 1 then 0 else 1
  n i := if i = 0 then t else if i = 1 then 1 - t else 0
  p i := if i = 0 then t else if i = 1 then 0 else 1 - t
  score := by intro i; split_ifs <;> simp [hq, hq']
  neg := by intro i; split_ifs <;> linarith
  pos := by intro i; split_ifs <;> linarith
  ns := by simp [Fin.sum_univ_succ]
  ps := by simp [Fin.sum_univ_succ]

theorem report_spec (b : Base) {t q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let L := report b t q ht ht' hq hq'
    L.x = t * q ∧ L.y = t * (1 - q) ∧ L.gap = |L.bias| := by
  intro L
  have hx : L.x = t * q := by
    change (∑ i : Fin 3, L.n i * L.s i) = t * q
    simp [Fin.sum_univ_succ, L, report]
  have hy : L.y = t * (1 - q) := by
    change (∑ i : Fin 3, L.p i * (1 - L.s i)) = t * (1 - q)
    simp [Fin.sum_univ_succ, L, report]
  refine ⟨hx, hy, le_antisymm (L.raw_bound.trans ?_) L.bias_le⟩
  rw [Law.bias, hx, hy]
  change (∑ i : Fin 3, |(1 - b.m) * (L.n i * L.s i) - b.m * (L.p i * (1 - L.s i))|) ≤ _
  simp [Fin.sum_univ_succ, L, report]

theorem realize (b : Base) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
    ∃ L : Law b, L.x = x ∧ L.y = y ∧ L.gap = |(1 - b.m) * x - b.m * y| := by
  have ht := add_nonneg hx hy
  obtain ⟨q, hq, hq', e⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ (x + y) * q = x := by
    rcases ht.eq_or_lt with z | pos
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨x / (x + y), div_nonneg hx ht, (div_le_one pos).mpr (by linarith),
        mul_div_cancel₀ _ pos.ne'⟩
  let L := report b _ _ ht hs hq hq'
  obtain ⟨h, g, f⟩ := report_spec b ht hs hq hq'
  have a : L.x = x := h.trans e
  have d : L.y = y := g.trans (by linarith)
  exact ⟨L, a, d, f.trans (by rw [Law.bias, a, d])⟩

namespace LP
variable {I J : Type} [Fintype I]

abbrev Vec (I : Type) := I → ℝ × ℝ

def scale (s : ℝ) (z : Vec I) : Vec I := fun i => (s * (z i).1, s * (z i).2)
def dot (w z : Vec I) := ∑ i, ((w i).1 * (z i).1 + (w i).2 * (z i).2)
def err (m : I → Base) (z : Vec I) (i : I) :=
  (1 - (m i).m) * (z i).1 - (m i).m * (z i).2
def rates {m : I → Base} (L : (i : I) → Law (m i)) : Vec I := fun i => ((L i).x, (L i).y)

theorem dot_scale (w z : Vec I) (s : ℝ) : dot w (scale s z) = s * dot w z := by
  rw [dot, dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [scale]; ring

omit [Fintype I] in
theorem err_scale (m : I → Base) (z : Vec I) (s : ℝ) (i : I) :
    err m (scale s z) i = s * err m z i := by
  simp only [err, scale]
  ring

def Nonneg (z : Vec I) := ∀ i, 0 ≤ (z i).1 ∧ 0 ≤ (z i).2

omit [Fintype I] in
theorem realize_ray [Finite I] (m : I → Base) (z : Vec I) (h : Nonneg z) :
    ∃ s : ℝ, 0 < s ∧ ∃ L : (i : I) → Law (m i),
      rates L = scale s z ∧ ∀ i, (L i).gap = s * |err m z i| := by
  let _ := Fintype.ofFinite I
  let f := fun i => (z i).1 + (z i).2
  have hf : ∀ i, 0 ≤ f i := fun i => add_nonneg (h i).1 (h i).2
  let d := (∑ i, f i) + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => hf i)) zero_lt_one
  let s := 1 / d
  have hs : 0 < s := one_div_pos.mpr hd
  have each (i : I) : ∃ L : Law (m i), L.x = s * (z i).1 ∧ L.y = s * (z i).2 ∧
      L.gap = |err m (scale s z) i| := by
    apply realize _ (mul_nonneg hs.le (h i).1) (mul_nonneg hs.le (h i).2)
    have he : f i ≤ ∑ j, f j := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
    rw [← mul_add, mul_comm, ← div_eq_mul_one_div]
    exact (div_le_one hd).mpr (he.trans (le_add_of_nonneg_right zero_le_one))
  choose L hx hy hg using each
  refine ⟨s, hs, L, funext fun i => Prod.ext (hx i) (hy i), fun i => ?_⟩
  rw [hg, err_scale, abs_mul, abs_of_pos hs]

/-- Zero budgets impose exact constraints. The coefficient vectors may encode
any linear comparisons, including edges of a partial comparison graph. -/
structure Problem (I J : Type) where
  m : I → Base
  row : J → Vec I
  obj : Vec I
  cal : I → ℝ
  tol : J → ℝ
  hc : ∀ i, 0 ≤ cal i
  ht : ∀ j, 0 ≤ tol j

namespace Problem
variable (P : Problem I J)

def feasible (z : Vec I) (d : ℝ) := Nonneg z ∧
  (∀ i, |err P.m z i| ≤ d * P.cal i) ∧ (∀ j, |dot (P.row j) z| ≤ d * P.tol j)

def upper (K : ℝ) := ∀ z, P.feasible z 1 → dot P.obj z ≤ K

def bound (K : ℝ) := ∀ (L : (i : I) → Law (P.m i)) (d : ℝ), 0 ≤ d →
  (∀ i, (L i).gap ≤ d * P.cal i) →
  (∀ j, |dot (P.row j) (rates L)| ≤ d * P.tol j) → dot P.obj (rates L) ≤ d * K

theorem rescale {z : Vec I} {d s : ℝ} (h : P.feasible z d) (hs : 0 < s) :
    P.feasible (scale s z) (s * d) := by
  refine ⟨fun i => ⟨mul_nonneg hs.le (h.1 i).1, mul_nonneg hs.le (h.1 i).2⟩,
    fun i => ?_, fun j => ?_⟩
  · rw [err_scale, abs_mul, abs_of_pos hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.1 i) hs.le
  · rw [dot_scale, abs_mul, abs_of_pos hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2 j) hs.le

theorem homogeneous {K : ℝ} (h : P.upper K) {d : ℝ} (hd : 0 ≤ d)
    {z : Vec I} (hz : P.feasible z d) : dot P.obj z ≤ d * K := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    rw [zero_mul]
    by_contra! hp
    let s := (|K| + 1) / dot P.obj z
    have hs : 0 < s := div_pos (by positivity) hp
    have e := P.rescale hz hs
    rw [mul_zero] at e
    have f : P.feasible (scale s z) 1 := by
      refine ⟨e.1, fun i => (e.2.1 i).trans ?_, fun j => (e.2.2 j).trans ?_⟩
      · simpa using P.hc i
      · simpa using P.ht j
    have g := h _ f
    rw [dot_scale, show s * dot P.obj z = |K| + 1 from div_mul_cancel₀ _ hp.ne'] at g
    linarith [le_abs_self K]
  · have e := P.rescale hz (one_div_pos.mpr hd)
    rw [one_div_mul_cancel hd.ne'] at e
    have f := h _ e
    rw [dot_scale, mul_comm, ← div_eq_mul_one_div, div_le_iff₀ hd, mul_comm K] at f
    exact f

omit [Fintype I] in
theorem nonneg_rates (L : (i : I) → Law (P.m i)) : Nonneg (rates L) := by
  intro i
  change 0 ≤ (L i).x ∧ 0 ≤ (L i).y
  unfold Law.x Law.y
  exact ⟨Finset.sum_nonneg fun k _ => mul_nonneg ((L i).neg k) ((L i).score k).1,
    Finset.sum_nonneg fun k _ => mul_nonneg ((L i).pos k)
      (sub_nonneg.mpr ((L i).score k).2)⟩

/-- The law-level bound holds exactly for the upper bounds of the normalized LP. -/
theorem exact_lp (K : ℝ) : P.bound K ↔ P.upper K := by
  constructor
  · intro h z hz
    obtain ⟨s, hs, L, e, g⟩ := realize_ray P.m z hz.1
    have a := P.rescale hz hs
    rw [mul_one] at a
    have f := h L s hs.le (fun i => by
      rw [g]
      exact (mul_le_mul_of_nonneg_left (by simpa using hz.2.1 i :
        |err P.m z i| ≤ P.cal i) hs.le)) (by rw [e]; exact a.2.2)
    rw [e, dot_scale] at f
    exact le_of_mul_le_mul_left f hs
  · intro h L d hd g e
    exact P.homogeneous h hd ⟨P.nonneg_rates L, fun i => ((L i).bias_le).trans (g i), e⟩

/-- Measuring only absolute mean bias gives exactly the same best constant. -/
theorem mean_iff (K : ℝ) : P.bound K ↔
    ∀ (L : (i : I) → Law (P.m i)) (d : ℝ), 0 ≤ d →
      (∀ i, |(L i).bias| ≤ d * P.cal i) →
      (∀ j, |dot (P.row j) (rates L)| ≤ d * P.tol j) → dot P.obj (rates L) ≤ d * K := by
  constructor
  · intro h L d hd g e
    exact P.homogeneous ((P.exact_lp K).mp h) hd ⟨P.nonneg_rates L, g, e⟩
  · intro h L d hd g e
    exact h L d hd (fun i => (L i).bias_le.trans (g i)) e

/-- A zero-defect nonnegative direction cannot have positive objective
if there is any finite uniform bound. -/
theorem kernel_obstruction {K : ℝ} (h : P.bound K) {z : Vec I}
    (hz : P.feasible z 0) : dot P.obj z ≤ 0 := by
  simpa using P.homogeneous ((P.exact_lp K).mp h) le_rfl hz

variable [Fintype J]

def price (v : I → ℝ) (w : J → ℝ) :=
  (∑ i, |v i| * P.cal i) + ∑ j, |w j| * P.tol j

/-- Functional form of transpose domination on the nonnegative cone. -/
def dominates (v : I → ℝ) (w : J → ℝ) : Prop :=
  ∀ z, Nonneg z → dot P.obj z ≤
    (∑ i, v i * err P.m z i) + ∑ j, w j * dot (P.row j) z

theorem certificate {v : I → ℝ} {w : J → ℝ} (h : P.dominates v w) :
    P.bound (P.price v w) := by
  rw [P.exact_lp]
  intro z hz
  apply (h z hz.1).trans
  have term (a r d : ℝ) (e : |r| ≤ 1 * d) : a * r ≤ |a| * d := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using e) (abs_nonneg _)
  exact add_le_add (Finset.sum_le_sum fun i _ => term _ _ _ (hz.2.1 i))
    (Finset.sum_le_sum fun j _ => term _ _ _ (hz.2.2 j))

/-- Matching feasible and dual values certify the least constant.
The scaling proof of exact_lp supplies the realizing finite laws. -/
theorem matching {v : I → ℝ} {w : J → ℝ} (h : P.dominates v w)
    {z : Vec I} (hz : P.feasible z 1) (he : dot P.obj z = P.price v w) :
    P.bound (P.price v w) ∧ ∀ K, P.bound K → P.price v w ≤ K := by
  refine ⟨P.certificate h, fun K hk => ?_⟩
  rw [← he]
  exact (P.exact_lp K).mp hk z hz

end Problem
end LP
end Calibration
