module
public import LeanSmallProblems.CalibrationLP
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

/-! Minimum population calibration gap at fixed conditional rates, for finite laws.
All summations in the lower bound use merged score bins. -/
@[expose] public section
noncomputable section
namespace Calibration.Square

variable {b : Base}

def value (U V P Q : ℝ) := max |U - V| (U + V - 2 * Real.sqrt (P * Q))

def optimum (b : Base) (x y : ℝ) :=
  value ((1 - b.m) * x) (b.m * y) ((1 - b.m) * (1 - x)) (b.m * (1 - y))

variable (L : Law b)

def atom (f : Fin L.size → ℝ) (s : ℝ) := ∑ i ∈ L.bin s, f i

theorem total (f : Fin L.size → ℝ) :
    ∑ s ∈ L.scores, atom L f s = ∑ i, f i := by
  unfold atom Law.bin Law.scores
  exact Finset.sum_fiberwise_of_maps_to (g := L.s)
    (fun i hi => Finset.mem_image_of_mem L.s hi) _

def N (s : ℝ) := atom L (fun i => (1 - b.m) * L.n i) s
def Y (s : ℝ) := atom L (fun i => b.m * L.p i) s
def u (s : ℝ) := s * N L s
def v (s : ℝ) := (1 - s) * Y L s
def p (s : ℝ) := (1 - s) * N L s
def q (s : ℝ) := s * Y L s
def h (s : ℝ) := min (u L s) (v L s)

theorem positive {s : ℝ} (hs : s ∈ L.scores) :
    0 ≤ u L s ∧ 0 ≤ v L s ∧ 0 ≤ p L s ∧ 0 ≤ q L s := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  have a : 0 ≤ N L (L.s i) := Finset.sum_nonneg (s := L.bin (L.s i)) fun j _ =>
    mul_nonneg (sub_nonneg.mpr b.hi.le) (L.neg j)
  have d : 0 ≤ Y L (L.s i) := Finset.sum_nonneg (s := L.bin (L.s i))
    fun j _ => mul_nonneg b.lo.le (L.pos j)
  obtain ⟨e, f⟩ := L.score i
  exact ⟨mul_nonneg e a, mul_nonneg (sub_nonneg.mpr f) d,
    mul_nonneg (sub_nonneg.mpr f) a, mul_nonneg e d⟩

theorem sum_u : ∑ s ∈ L.scores, u L s = (1 - b.m) * L.x := by
  rw [Law.x, Finset.mul_sum, ← total L]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold u N atom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  rw [(Finset.mem_filter.mp hi).2]
  ring

theorem sum_v : ∑ s ∈ L.scores, v L s = b.m * L.y := by
  rw [Law.y, Finset.mul_sum, ← total L]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold v Y atom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  rw [(Finset.mem_filter.mp hi).2]
  ring

theorem sum_p : ∑ s ∈ L.scores, p L s = (1 - b.m) * (1 - L.x) := by
  have e : ∑ s ∈ L.scores, (p L s + u L s) = 1 - b.m := by
    calc
      _ = ∑ s ∈ L.scores, N L s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold p u
        ring
      _ = _ := by unfold N; rw [total, ← Finset.mul_sum, L.ns, mul_one]
  rw [Finset.sum_add_distrib, sum_u] at e
  linarith

theorem sum_q : ∑ s ∈ L.scores, q L s = b.m * (1 - L.y) := by
  have e : ∑ s ∈ L.scores, (q L s + v L s) = b.m := by
    calc
      _ = ∑ s ∈ L.scores, Y L s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold q v
        ring
      _ = _ := by unfold Y; rw [total, ← Finset.mul_sum, L.ps, mul_one]
  rw [Finset.sum_add_distrib, sum_v] at e
  linarith

theorem gap_identity : L.gap = (1 - b.m) * L.x + b.m * L.y -
    2 * ∑ s ∈ L.scores, h L s := by
  rw [← sum_u, ← sum_v, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : L.residual s = u L s - v L s := by
    unfold Law.residual Law.mass Law.yes u v Y N atom
    rw [Finset.sum_add_distrib]
    ring
  rw [e, h]
  rcases le_total (u L s) (v L s) with a | a
  · rw [min_eq_left a, abs_of_nonpos (sub_nonpos.mpr a)]
    ring
  · rw [min_eq_right a, abs_of_nonneg (sub_nonneg.mpr a)]
    ring

theorem local_sq {s : ℝ} (hs : s ∈ L.scores) : h L s ^ 2 ≤ p L s * q L s := by
  obtain ⟨a, d, _⟩ := positive L hs
  rw [sq]
  refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min a d) a).trans_eq ?_
  unfold u v p q
  ring

theorem lower : optimum b L.x L.y ≤ L.gap := by
  have e := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul L.scores
    (f := p L) (g := q L) (r := h L) (fun _ hs => (positive L hs).2.2.1)
    (fun _ hs => (positive L hs).2.2.2) (fun _ hs => local_sq L hs)
  rw [sum_p, sum_q] at e
  refine max_le L.bias_le ?_
  rw [gap_identity]
  linarith [Real.le_sqrt_of_sq_le e]

/-- Allocate conditional masses a,d to the middle score w, with any remaining
errors at the endpoints. The middle bin is calibrated, even if empty. -/
theorem three (b : Base) (x y a d w H : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (f : a * w ≤ x) (g : d * (1 - w) ≤ y)
    (j : a * (1 - w) ≤ 1 - x) (k : d * w ≤ 1 - y)
    (e : (1 - b.m) * (a * w) = H) (i : b.m * (d * (1 - w)) = H) :
    ∃ T : Law b, T.size = 3 ∧ T.x = x ∧ T.y = y ∧
      T.gap ≤ (1 - b.m) * x + b.m * y - 2 * H := by
  let T : Law b := {
    size := 3
    s l := if l = 0 then w else if l = 1 then 0 else 1
    n l := if l = 0 then a else if l = 1 then 1 - x - a * (1 - w) else x - a * w
    p l := if l = 0 then d else if l = 1 then y - d * (1 - w) else 1 - y - d * w
    score := by intro l; split_ifs <;> simp [hw, hw']
    neg := by intro l; split_ifs <;> linarith
    pos := by intro l; split_ifs <;> linarith
    ns := by simp [Fin.sum_univ_succ]; ring
    ps := by simp [Fin.sum_univ_succ]; ring }
  refine ⟨T, rfl, ?_, ?_, T.raw_bound.trans ?_⟩
  · change (∑ l : Fin 3, T.n l * T.s l) = x
    simp [Fin.sum_univ_succ, T]
  · change (∑ l : Fin 3, T.p l * (1 - T.s l)) = y
    simp [Fin.sum_univ_succ, T]
  · change (∑ l : Fin 3, |(1 - b.m) * (T.n l * T.s l) - b.m * (T.p l * (1 - T.s l))|) ≤ _
    have hf := mul_nonneg (sub_nonneg.mpr b.hi.le) (sub_nonneg.mpr f)
    have hg := mul_nonneg b.lo.le (sub_nonneg.mpr g)
    simp [Fin.sum_univ_succ, T, e, i, abs_of_nonneg hf, abs_of_nonneg hg]
    linarith

/-- Factor the overlap into two correct masses. H=0 needs no division. -/
theorem allocate {H P Q : ℝ} (hh : 0 ≤ H) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hs : H ^ 2 ≤ P * Q) :
    ∃ w A B : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ A ∧ 0 ≤ B ∧
      A * w = H ∧ B * (1 - w) = H ∧ A * (1 - w) ≤ P ∧ B * w ≤ Q := by
  rcases hh.eq_or_lt with h0 | h0
  · subst H
    exact ⟨0, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by simp, by simp,
      by simpa using hp, by simpa using hq⟩
  have pp : 0 < P := by
    rcases hp.eq_or_lt with z | e
    · rw [← z, zero_mul] at hs
      nlinarith
    · exact e
  have ht := add_pos h0 pp
  refine ⟨H / (H + P), H + P, H * (H + P) / P, (div_pos h0 ht).le,
    (div_le_one ht).mpr (by linarith), ht.le, by positivity, mul_div_cancel₀ _ ht.ne',
    ?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [mul_sub, mul_div_cancel₀ _ ht.ne']
    linarith
  · calc
      _ = H ^ 2 / P := by field_simp
      _ ≤ Q := (div_le_iff₀ pp).mpr (by linarith)

theorem attain (b : Base) {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ∃ T : Law b, T.size = 3 ∧ T.x = x ∧ T.y = y ∧ T.gap = optimum b x y := by
  let U := (1 - b.m) * x
  let V := b.m * y
  let P := (1 - b.m) * (1 - x)
  let Q := b.m * (1 - y)
  let R := Real.sqrt (P * Q)
  let H := min (min U V) R
  have hn := sub_pos.mpr b.hi
  have hm := b.lo
  have hp := mul_nonneg hn.le (sub_nonneg.mpr hx')
  have hq := mul_nonneg hm.le (sub_nonneg.mpr hy')
  have hh : 0 ≤ H := le_min (le_min (mul_nonneg hn.le hx) (mul_nonneg hm.le hy))
    (Real.sqrt_nonneg _)
  have hr : H ≤ R := min_le_right _ _
  have hs : H ^ 2 ≤ P * Q :=
    (pow_le_pow_left₀ hh hr 2).trans_eq (Real.sq_sqrt (mul_nonneg hp hq))
  obtain ⟨w, A, B, h1, h2, ha, hd, e, i, j, k⟩ := allocate hh hp hq hs
  have hU : H ≤ U := (min_le_left _ _).trans (min_le_left _ _)
  have hV : H ≤ V := (min_le_left _ _).trans (min_le_right _ _)
  have f : (1 - b.m) * (A / (1 - b.m) * w) = H := by
    rw [← mul_assoc, mul_div_cancel₀ _ hn.ne', e]
  have g : b.m * (B / b.m * (1 - w)) = H := by
    rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', i]
  obtain ⟨T, sz, tx, ty, hg⟩ := three b x y _ _ w H (div_nonneg ha hn.le)
    (div_nonneg hd hm.le) h1 h2
    (le_of_mul_le_mul_left (f.le.trans hU) hn)
    (le_of_mul_le_mul_left (g.le.trans hV) hm)
    (by apply le_of_mul_le_mul_left _ hn; rw [← mul_assoc, mul_div_cancel₀ _ hn.ne']; exact j)
    (by apply le_of_mul_le_mul_left _ hm; rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']; exact k)
    f g
  refine ⟨T, sz, tx, ty, le_antisymm (hg.trans ?_) (by rw [← tx, ← ty]; exact lower T)⟩
  change U + V - 2 * min (min U V) R ≤ max |U - V| (U + V - 2 * R)
  rcases le_total (min U V) R with h | h
  · rw [min_eq_left h]
    apply le_max_of_le_left
    rcases le_total U V with l | l
    · rw [min_eq_left l, abs_of_nonpos (sub_nonpos.mpr l)]
      linarith
    · rw [min_eq_right l, abs_of_nonneg (sub_nonneg.mpr l)]
      linarith
  · rw [min_eq_right h]
    exact le_max_right _ _

end Calibration.Square
