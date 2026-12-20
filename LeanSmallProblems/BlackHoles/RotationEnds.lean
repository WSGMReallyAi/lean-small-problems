module
public import LeanSmallProblems.BlackHoles.RotationBarrier

/-! # Comparison at infinity after removing the axial zero
x = h/r. The inner boundary is x = b, the outer boundary x = 0.
The spherical operator is (1-y²) f'' - (2m+2)y f' including both poles.
-/
@[expose] public section
noncomputable section
namespace RotationEnds
open Set RotationBarrier

def strip (b : ℝ) := Icc (0 : ℝ) b ×ˢ Icc (-1 : ℝ) 1

/-- Scalar amplitude after subtraction of the proposed upper barrier. -/
structure Tail (b : ℝ) where
  f : Point → ℝ
  fx : Point → ℝ
  fy : Point → ℝ
  R : Point → ℝ
  yy : Point → ℝ
  cont : ContinuousOn f (strip b)
  ends : ∀ y ∈ Icc (-1 : ℝ) 1, f (0, y) ≤ 0 ∧ f (b, y) ≤ 0
  dx : ∀ x ∈ Ioo (0 : ℝ) b, ∀ y ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun a => f (a, y)) (fx (x, y)) x
  flux : ∀ x ∈ Ioo (0 : ℝ) b, ∀ y ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun a => (1 - a) * fx (a, y)) (R (x, y)) x
  dy : ∀ x ∈ Ioo (0 : ℝ) b, ∀ y ∈ Ioo (-1 : ℝ) 1,
    HasDerivAt (fun t => f (x, t)) (fy (x, y)) y
  ddy : ∀ x ∈ Ioo (0 : ℝ) b, ∀ y ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun t => fy (x, t)) (yy (x, y)) y

theorem polar {b m x y : ℝ} (u : Tail b) (hm : 0 ≤ m) (hx : x ∈ Ioo (0 : ℝ) b)
    (hy : y ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t => u.f (x, t)) (Icc (-1 : ℝ) 1) y) :
    (1 - y ^ 2) * u.yy (x, y) - (2 * m + 2) * y * u.fy (x, y) ≤ 0 := by
  have hx' := Ioo_subset_Icc_self hx
  have hf := RotationBarrier.flux (f := fun t => u.f (x, t)) (v := fun t => u.fy (x, t))
    (p := fun t => 1 - t ^ 2) (by norm_num : (-1:ℝ) < 1) hy
    (u.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx',ht⟩))
    (u.dy x hx) (fun t ht => by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le)])
    (by rintro (h|h) <;> norm_num [h])
    ((((hasDerivAt_id' y).pow 2).const_sub 1).mul (u.ddy x hx y hy)) hmax
  have he : y * u.fy (x, y) ≥ 0 := by
    rcases hy.1.eq_or_lt with h|h
    · subst y; norm_num at hf ⊢; linarith
    rcases hy.2.eq_or_lt with g|g
    · subst y; norm_num at hf ⊢; linarith
    have hd := (hmax.isLocalMax (Icc_mem_nhds h g)).hasDerivAt_eq_zero (u.dy x hx y ⟨h,g⟩)
    rw [hd, mul_zero]
  norm_num at hf
  linarith [mul_nonneg hm he]

theorem comparison {b m : ℝ} (u : Tail b) (hb : 0 < b) (hb' : b < 1) (hm : 0 < m)
    (hu : ∀ x ∈ Ioo (0 : ℝ) b, ∀ y ∈ Icc (-1 : ℝ) 1,
      (m * (m + 1) - m ^ 2 * x) * u.f (x, y) ≤
      x ^ 2 * u.R (x, y) + (1 - y ^ 2) * u.yy (x, y) - (2 * m + 2) * y * u.fy (x, y))
    (z : Point) (hz : z ∈ strip b) : u.f z ≤ 0 := by
  by_contra! h
  have hc : IsCompact (strip b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨x,y⟩, hxy, hmax⟩ := hc.exists_isMaxOn ⟨z,hz⟩ u.cont
  have hpos : 0 < u.f (x, y) := h.trans_le (hmax hz)
  have hy : y ∈ Icc (-1 : ℝ) 1 := hxy.2
  have hx : x ∈ Ioo (0 : ℝ) b := by
    refine ⟨hxy.1.1.lt_of_ne ?_, hxy.1.2.lt_of_ne ?_⟩
    · change 0 ≠ x
      rintro rfl
      exact (u.ends _ hy).1.not_gt hpos
    · change x ≠ b
      rintro rfl
      exact (u.ends _ hy).2.not_gt hpos
  have hr := RotationBarrier.flux (f := fun t => u.f (t, y)) (v := fun t => u.fx (t, y))
    (p := fun t => 1 - t) hb (show x ∈ Icc (0 : ℝ) b from hxy.1)
    (u.cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hy⟩))
    (fun t ht => u.dx t ht y hy) (fun t ht => sub_nonneg.mpr (ht.2.trans hb').le)
    (by rintro (g|g)
        · exact (hx.1.ne' g).elim
        · exact (hx.2.ne g).elim)
    (u.flux x hx y hy) (fun _ ht => hmax (show (_, y) ∈ strip b from ⟨ht,hy⟩))
  have ha := polar u hm.le hx hy (fun _ ht => hmax (show (x, _) ∈ strip b from ⟨hxy.1,ht⟩))
  have hV : 0 < m * (m + 1) - m ^ 2 * x := by
    nlinarith [mul_pos (pow_pos hm 2) (sub_pos.mpr (hx.2.trans hb'))]
  linarith [hu x hx y hy, mul_pos hV hpos, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hr]

/-- Discrete energy decay used on four-dimensional auxiliary balls.
The step ratio a represents λ^(7/2). -/
theorem iteration {E : ℕ → ℝ} {a K : ℝ} (ha : 0 ≤ a) (h0 : E 0 ≤ K)
    (hs : ∀ n, E (n + 1) ≤ a / 2 * E n + a ^ (n + 1) * K / 2) (n : ℕ) :
    E n ≤ a ^ n * K := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    refine (hs n).trans ?_
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih ha]

end RotationEnds
