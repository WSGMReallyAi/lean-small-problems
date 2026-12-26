module
public import LeanSmallProblems.BlackHoles.RotationFloorStair

/-! # Scalar shooting at a fixed mass
On a monotone excursion use the scalar distance from the starting value
as independent variable. The application to return and exit signs, and
the existence of the two comparison trajectories, are in the paper.
-/
@[expose] public section
noncomputable section
namespace RotationFloorExit
open Set Filter Topology

/-- With a positive mass difference the two curves cannot continue
side by side to arbitrarily large scalar distance. -/
theorem width {u v p q : ℝ → ℝ} {b δ : ℝ}
    (hb : 0 ≤ b) (hd : 0 < δ) (gap : δ < u 0 - v 0)
    (cu : ContinuousOn u (Icc 0 b)) (cv : ContinuousOn v (Icc 0 b))
    (vpos : ∀ x ∈ Icc 0 b, 0 ≤ v x)
    (pp : ∀ x ∈ Ico 0 b, 0 ≤ p x) (qp : ∀ x ∈ Ico 0 b, 0 ≤ q x)
    (shell : ∀ x ∈ Ico 0 b, u x ^ 2 + p x ^ 2 = v x ^ 2 + q x ^ 2)
    (du : ∀ x ∈ Ico 0 b, HasDerivAt u (-p x / 2) x)
    (dv : ∀ x ∈ Ico 0 b, HasDerivAt v (-q x / 2) x) :
    δ * b ≤ 2 * v 0 := by
  have pq (x : ℝ) (hx : x ∈ Ico 0 b) (e : δ ≤ u x - v x) : p x < q x ∧ δ ≤ q x := by
    have h := vpos x ⟨hx.1,hx.2.le⟩
    have k : δ ^ 2 ≤ u x ^ 2 - v x ^ 2 := by
      nlinarith [mul_nonneg h hd.le, sq_le_sq₀ hd.le (hd.le.trans e) |>.mpr e]
    exact ⟨by nlinarith [shell x hx,pp x hx,qp x hx],
      by nlinarith [shell x hx,qp x hx,sq_nonneg (p x)]⟩
  have keep (y : ℝ) (hy : y ∈ Icc 0 b) : δ ≤ u y - v y := by
    have sub := Icc_subset_Icc_right (a₁ := b) (b := (0 : ℝ)) hy.2
    refine sub_nonneg.mp (RotationFloorStair.noDown
      (f := fun x => u x - v x - δ) hy.1
      (((cu.sub cv).sub continuousOn_const).mono sub) (sub_nonneg.mpr gap.le) ?_)
    intro x hx he
    have i : x ∈ Ico 0 b := ⟨hx.1,hx.2.trans_le hy.2⟩
    have h := (pq x i (sub_eq_zero.mp he).ge).1
    exact ⟨_,by linarith,((du x i).sub (dv x i)).sub_const δ⟩
  have a : AntitoneOn (fun x => v x + δ / 2 * x) (Icc 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun x => -q x / 2 + δ / 2 * 1)
      (cv.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact ((dv x ⟨hx.1.le,hx.2⟩).add ((hasDerivAt_id' x).const_mul (δ/2))).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      linarith [(pq x ⟨hx.1.le,hx.2⟩ (keep x (Ioo_subset_Icc_self hx))).2]
  have h : v b + δ / 2 * b ≤ v 0 + δ / 2 * 0 :=
    a (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  linarith [vpos b (right_mem_Icc.mpr hb)]

/-- A continuous exit sign taking opposite signs must pass through zero.
In the shooting argument the shell forbids that zero at a finite exit. -/
theorem opposite {a b : ℝ} {s : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn s (Icc a b)) (ha : s a < 0) (hb : 0 < s b)
    (ne : ∀ x ∈ Icc a b, s x ≠ 0) : False := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hab hc (show (0 : ℝ) ∈ Icc (s a) (s b)
    from ⟨ha.le,hb.le⟩)
  exact ne x hx h

theorem countableFromCuts {B : Set ℝ} {w : ℝ} (hw : B ⊆ Ioi w)
    (fin : ∀ ε > 0, (B ∩ Ici (w + ε)).Finite) : B.Countable := by
  have h (n : ℕ) := (fin (1 / ((n : ℝ)+1)) (by positivity)).countable
  apply (countable_iUnion h).mono
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < x-w from sub_pos.mpr (hw hx))
  exact mem_iUnion.mpr ⟨n,hx,show w + 1 / ((n : ℝ)+1) ≤ x by linarith⟩

end RotationFloorExit
