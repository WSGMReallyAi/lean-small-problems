module
public import LeanSmallProblems.BlackHoles.RotationFloorDistortion

/-! # Ordered activation with zero-speed intervals
For v = w/V one has v' = Dv − √(1−v²), D = −V'/V.
Comparison uses the monotone right hand side and allows v = 1.
-/
@[expose] public section
noncomputable section
namespace RotationFloorActivation
open Real Set

def rhs (D v : ℝ) := D * v - √(1 - v ^ 2)

theorem order {D E x y : ℝ} (hd : 0 ≤ D) (h : D ≤ E) (hy : 0 ≤ y) (le : y ≤ x) :
    rhs D y ≤ rhs E x := by
  exact sub_le_sub (mul_le_mul h le hy (hd.trans h))
    (sqrt_le_sqrt (by nlinarith))

structure Profile (D v : ℝ → ℝ) (l r : ℝ) : Prop where
  cont : ContinuousOn v (Icc l r)
  nonneg : ∀ x ∈ Icc l r, 0 ≤ v x
  bound : ∀ x ∈ Icc l r, v x ≤ 1
  deriv : ∀ x ∈ Ioo l r, HasDerivAt v (rhs (D x) (v x)) x

variable {D E v w : ℝ → ℝ} {l r : ℝ}

theorem compareEnd (lr : l ≤ r) (a : Profile D v l r) (b : Profile E w l r)
    (pd : ∀ x ∈ Ioo l r, 0 ≤ D x) (de : ∀ x ∈ Ioo l r, D x ≤ E x)
    (endEq : v r = w r) : w l ≤ v l := by
  have k := RotationFloorDistortion.reverseBound (D := fun x => w x - v x)
    (v := fun x => rhs (E x) (w x) - rhs (D x) (v x)) lr (le_refl 0)
    (b.cont.sub a.cont) (fun x hx => (b.deriv x hx).sub (a.deriv x hx))
    (fun x hx hu => by
      rw [neg_zero]
      exact sub_nonneg.mpr (order (pd x hx) (de x hx)
        (a.nonneg x (Ioo_subset_Icc_self hx)) (sub_nonneg.mp hu)))
  simpa [endEq] using k

theorem restrict (a : Profile D v l r) {x y : ℝ} (xl : l ≤ x) (yr : y ≤ r) :
    Profile D v x y := by
  have sub := Icc_subset_Icc xl yr
  exact ⟨a.cont.mono sub, fun t h => a.nonneg t (sub h), fun t h => a.bound t (sub h),
    fun t h => a.deriv t (Ioo_subset_Ioo xl yr h)⟩

theorem activeMono {a : ℝ} (ha : a ≤ r)
    (x : Profile D v l r) (y : Profile E w l r)
    (pd : ∀ t ∈ Ioo l r, 0 ≤ D t) (de : ∀ t ∈ Ioo l r, D t ≤ E t)
    (eq : v r = w r) (active : ∀ t ∈ Icc l a, v t < 1) :
    ∀ t ∈ Icc l a, w t < 1 := by
  intro t h
  have c := compareEnd (h.2.trans ha) (restrict x h.1 le_rfl) (restrict y h.1 le_rfl)
    (fun z hz => pd z ⟨h.1.trans_lt hz.1, hz.2⟩)
    (fun z hz => de z ⟨h.1.trans_lt hz.1, hz.2⟩) eq
  exact c.trans_lt (active t h)

theorem stuck (a : Profile D v l r) (b : Profile D w l r)
    (pd : ∀ t ∈ Ioo l r, 0 ≤ D t)
    (orderAt : ∀ t ∈ Icc l r, w t ≤ v t)
    (drop : w l < v l) : ∀ t ∈ Icc l r, w t < 1 := by
  intro t h
  by_contra! pos
  have eq : v t = w t := le_antisymm ((a.bound t h).trans pos) (orderAt t h)
  exact drop.not_ge (compareEnd h.1 (restrict b le_rfl h.2) (restrict a le_rfl h.2)
    (fun z hz => pd z ⟨hz.1, hz.2.trans_le h.2⟩) (fun _ _ => le_rfl) eq.symm)

theorem gapPersists {x y u p q V K : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (shell : u ^ 2 + p ^ 2 = V ^ 2 + K ^ 2) (zero : y ^ 2 + q ^ 2 = V ^ 2)
    (hx : x = (K ^ 2 - p ^ 2) / p + q) (pinned : u = y) :
    0 ≤ x := by
  subst u
  have c : q ≤ p := by nlinarith [sq_nonneg K]
  rw [hx, add_comm, ← neg_le_iff_add_nonneg', le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right c hq]

/-- A crossing profile cannot stay small through a long string of weak
gates. The terminal bound follows from the common tail estimate. -/
theorem amplify {Y Z b ε : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (cap : Z ≤ 1)
    (lb : 3 / 4 ≤ b) (deficit : 1 - ε / 2 ≤ b ^ 2)
    (jump : (Y + b) ^ 2 ≤ Z ^ 2 + (1 - ε)) :
    3 / 2 * Y + ε / 2 ≤ Z := by
  nlinarith only [mul_le_mul_of_nonneg_left lb hY, sq_nonneg Y,
    mul_le_mul_of_nonneg_left cap hZ, deficit, jump]

theorem cutoff {Y : ℕ → ℝ} {ε : ℝ} {n : ℕ} (init : 0 ≤ Y 0)
    (rise : ∀ i < n, 3 / 2 * Y i + ε / 2 ≤ Y (i + 1))
    (cap : Y n ≤ 1) : ((3 / 2 : ℝ) ^ n - 1) * ε ≤ 1 := by
  suffices ((3 / 2 : ℝ) ^ n - 1) * ε ≤ Y n from this.trans cap
  clear cap
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [pow_succ]
    linarith [rise n (by omega), ih fun i hi => rise i (by omega)]

end RotationFloorActivation
