module
public import LeanSmallProblems.CalibrationSquare

/-! Equality at the geometric-mean bound determines the merged joint masses. -/
@[expose] public section
noncomputable section
namespace Calibration.Square

private theorem slack {a b c k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    0 ≤ k ^ 2 * a + b - 2 * k * c ∧ (k ^ 2 * a + b - 2 * k * c = 0 → c = k * a ∧ b = k * c) := by
  have e : (k * a - c)^2 ≤ a * (k ^ 2 * a + b - 2 * k*c) := by nlinarith
  constructor
  · rcases ha.eq_or_lt with h | h
    · subst a
      have : c = 0 := by nlinarith
      simpa [this] using hb
    · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans e) h
  · intro z
    rw [z, mul_zero] at e
    have t : c = k * a := by nlinarith
    rw [t] at z ⊢
    constructor
    · rfl
    · linarith

variable {b : Base} (L : Law b)

private theorem outside {s : ℝ} (hs : s ∉ L.scores) : N L s = 0 ∧ Y L s = 0 := by
  have e : L.bin s = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi => hs ?_
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  simp [N, Y, atom, e]

private theorem pin {f : ℝ → ℝ} {a : ℝ} (empty : ∀ s ∉ L.scores, f s = 0)
    (only : ∀ s, s ≠ a → f s = 0) (s : ℝ) :
    f s = if s = a then ∑ t ∈ L.scores, f t else 0 := by
  rw [Finset.sum_eq_single a (fun t _ ne => only t ne) (empty a)]
  split
  · congr
  · exact only s ‹_›

/-- P and Q are the two correct masses. The overlap H is positive and saturates
Cauchy-Schwarz. No assumption of distinct raw bins is needed. -/
theorem rigid {P Q H : ℝ} (hp : 0 < P) (he : 0 < H) (hs : H ^ 2 = P * Q)
    (ep : (1 - b.m) * (1 - L.x) = P) (eq : b.m * (1 - L.y) = Q)
    (eg : L.gap = (1 - b.m) * L.x + b.m * L.y - 2 * H) (s : ℝ) :
    let w := H / (P + H)
    N L s = (if s = w then P + H else 0) +
      (if s = 1 then (1 - b.m) * L.x - H else 0) ∧
    Y L s = (if s = w then Q + H else 0) +
      (if s = 0 then b.m * L.y - H else 0) := by
  intro w
  let k := H / P
  have hk : 0 < k := div_pos he hp
  have ek : k * P = H := div_mul_cancel₀ _ hp.ne'
  have ek' : k * H = Q := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc, mul_comm H P, ← mul_assoc, ek]
    nlinarith
  have eh : ∑ t ∈ L.scores, h L t = H := by linarith [gap_identity L]
  have ez : ∑ t ∈ L.scores, (k ^ 2 * p L t + q L t - 2 * k * h L t) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_p, sum_q, ep, eq, eh, sq, mul_assoc k k P, ek]
    linarith
  have a (t : ℝ) (ht : t ∈ L.scores) :=
    slack (k := k) (positive L ht).2.2.1 (positive L ht).2.2.2 (local_sq L ht)
  have z (t : ℝ) : h L t = k * p L t ∧ q L t = k * h L t := by
    by_cases ht : t ∈ L.scores
    · exact (a t ht).2 ((Finset.sum_eq_zero_iff_of_nonneg (fun j hj => (a j hj).1)).mp ez t ht)
    · obtain ⟨f,g⟩ := outside L ht
      simp [h,u,v,p,q,f,g]
  have point (t : ℝ) : u L t * v L t = h L t ^ 2 := by
    calc
      _ = p L t * q L t := by unfold u v p q; ring
      _ = _ := by rw [(z t).2, (z t).1]; ring
  have equal (t : ℝ) (ht : h L t ≠ 0) : u L t = h L t ∧ v L t = h L t := by
    have f := point t
    rw [sq] at f
    rcases le_total (u L t) (v L t) with g | g
    · have i : u L t = h L t := (min_eq_left g).symm
      rw [i] at f
      exact ⟨i, mul_left_cancel₀ ht f⟩
    · have i : v L t = h L t := (min_eq_right g).symm
      rw [i] at f
      exact ⟨mul_right_cancel₀ ht f, i⟩
  have core (t : ℝ) (ne : t ≠ w) : p L t = 0 := by
    by_contra bad
    have ht : h L t ≠ 0 := by rw [(z t).1]; exact mul_ne_zero hk.ne' bad
    have e := (equal t ht).1.trans (z t).1
    have n : N L t ≠ 0 := right_ne_zero_of_mul bad
    unfold u p at e
    rw [← mul_assoc] at e
    have et := mul_right_cancel₀ n e
    apply ne
    apply (eq_div_iff (add_pos hp he).ne').mpr
    have e' := congrArg (fun x : ℝ => x * P) et
    linear_combination e' + (1 - t) * ek
  have h0 (t : ℝ) (ne : t ≠ w) : h L t = 0 := by rw [(z t).1, core t ne, mul_zero]
  have ni : N L s = (p L s + h L s) + (u L s - h L s) := by unfold p u; ring
  have yi : Y L s = (q L s + h L s) + (v L s - h L s) := by unfold q v; ring
  have pe := pin L (f := p L) (fun t ht => by simp [p, (outside L ht).1]) core s
  have he' := pin L (f := h L)
    (fun t ht => by simp [h,u,v,(outside L ht).1,(outside L ht).2]) h0 s
  have qe := pin L (f := q L) (a := w) (fun t ht => by simp [q,(outside L ht).2])
    (fun t ne => by rw [(z t).2, h0 t ne, mul_zero]) s
  have ue := pin L (f := fun t => u L t - h L t) (a := 1)
    (fun t ht => by simp [h,u,v,(outside L ht).1,(outside L ht).2])
    (fun t ne => by
      by_cases ht : h L t = 0
      · have i := (z t).1.symm.trans ht
        have j : p L t = 0 := (mul_eq_zero.mp i).resolve_left hk.ne'
        have n : N L t = 0 := (mul_eq_zero.mp j).resolve_left (sub_ne_zero.mpr (Ne.symm ne))
        simp [u,n,ht]
      · exact sub_eq_zero.mpr (equal t ht).1) s
  have ve := pin L (f := fun t => v L t - h L t) (a := 0)
    (fun t ht => by simp [h,u,v,(outside L ht).1,(outside L ht).2])
    (fun t ne => by
      by_cases ht : h L t = 0
      · have j : q L t = 0 := by rw [(z t).2, ht, mul_zero]
        have n : Y L t = 0 := (mul_eq_zero.mp j).resolve_left ne
        simp [v,n,ht]
      · exact sub_eq_zero.mpr (equal t ht).2) s
  rw [sum_p, ep] at pe
  rw [sum_q, eq] at qe
  rw [eh] at he'
  rw [Finset.sum_sub_distrib, sum_u, eh] at ue
  rw [Finset.sum_sub_distrib, sum_v, eh] at ve
  rw [ni, yi, ue, ve, pe, he', qe]
  split <;> simp

/-- The full support of the optimum in the strict regime. Support here means
positive total joint mass, independent of duplicated or empty bin labels. -/
theorem strict_support {P Q H : ℝ} (hp : 0 < P) (he : 0 < H) (hs : H ^ 2 = P * Q)
    (ep : (1 - b.m) * (1 - L.x) = P) (eq : b.m * (1 - L.y) = Q)
    (hu : H < (1 - b.m) * L.x) (hv : H < b.m * L.y)
    (opt : L.gap = optimum b L.x L.y) (s : ℝ) :
    0 < L.mass s ↔ s = 0 ∨ s = H / (P + H) ∨ s = 1 := by
  have hq : 0 < Q := pos_of_mul_pos_right (hs ▸ (sq_pos_of_pos he) : 0 < P * Q) hp.le
  have root : Real.sqrt (P * Q) = H := by rw [← hs, Real.sqrt_sq he.le]
  unfold optimum value at opt
  rw [ep, eq, root, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)] at opt
  obtain ⟨a,d⟩ := rigid L hp he hs ep eq opt s
  have m : L.mass s = N L s + Y L s := by
    unfold Law.mass N Y atom
    rw [Finset.sum_add_distrib]
  rw [m, a, d]
  by_cases z : s = 0
  · simp only [z, ite_true, true_or, iff_true]
    split_ifs <;> linarith
  by_cases w : s = H / (P + H)
  · simp only [w, ite_true, true_or, or_true, iff_true]
    split_ifs <;> linarith
  simp only [z, w, ite_false, false_or]
  split
  · exact iff_of_true (by linarith) ‹_›
  · simp [*]

end Calibration.Square
