module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A finite phase estimate for stochastic matrices

One unit-circle frequency with a small angular return is amplified by
sampling k+1 powers. All distances are chord lengths. This is one step
of the shrinking-gap argument, not the full matrix power estimate.
-/

@[expose] public section
noncomputable section
namespace Gill.Phase
variable {z : ℂ} {k : ℕ} {ε : ℝ}

theorem chord_upper (hz : ‖z‖ = 1) (m : ℕ) :
    ‖z ^ m - 1‖ ≤ m * ‖z - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, show z ^ m * z - 1 = z ^ m * (z - 1) + (z ^ m - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ]
    linarith

theorem chord_lower (hz : ‖z‖ = 1) (m : ℕ) (small : m * ‖z - 1‖ ≤ 1 / 2) :
    m * ‖z - 1‖ / 2 ≤ ‖z ^ m - 1‖ := by
  have err (j : ℕ) (hj : j ≤ m) :
      ‖z ^ j - 1 - j * (z - 1)‖ ≤ j * ‖z - 1‖ / 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : (j : ℝ) * ‖z - 1‖ ≤ 1 / 2 := by
        apply le_trans _ small
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ m by omega)) (by positivity)
      rw [pow_succ, Nat.cast_succ, show z ^ j * z - 1 - ((j : ℂ) + 1) * (z - 1) =
        (z ^ j - 1 - j * (z - 1)) + (z ^ j - 1) * (z - 1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, Nat.cast_succ]
      linarith [ih (by omega), mul_le_mul_of_nonneg_right
        ((chord_upper hz j).trans hj') (norm_nonneg (z-1))]
  have h := norm_sub_le (z ^ m - 1) (z ^ m - 1 - m * (z - 1))
  rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at h
  linarith [err m le_rfl]

private theorem repeat_index (pick : ℕ → Fin k) (h : ℕ) :
    ∃ i j : ℕ, i < j ∧ j ≤ k ∧ pick (h*i) = pick (h*j) := by
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k+1) => pick (h*i.val)) (by simp)
  rcases lt_or_gt_of_ne ne with l | l
  · exact ⟨i,j,l,by omega,e⟩
  · exact ⟨j,i,l,by omega,e.symm⟩

/-- If each power has a quadratic-distance approximation by one of k points
and the first chord is small, its length is linear in the error parameter. -/
theorem amplify (hk : 0 < k) (hz : ‖z‖ = 1) (he : 0 ≤ ε)
    (small : 4 * k * ‖z - 1‖ ≤ 1) (v : Fin k → ℂ) {x : ℂ} (hx : ‖x‖ = 1)
    (orbit : ∀ m : ℕ, ∃ i, ‖z ^ m * x - v i‖ ^ 2 ≤ 2 * m * ε) :
    ‖z - 1‖ ≤ 128 * (k : ℝ) ^ 2 * ε := by
  let b := ‖z - 1‖
  change 4 * k * b ≤ 1 at small
  change b ≤ _
  have hb : 0 ≤ b := norm_nonneg _
  rcases hb.eq_or_lt with e | pos
  · rw [← e]; positivity
  let h := ⌈1 / (4 * k * b)⌉₊
  have low : 1 ≤ (h : ℝ) * (4 * k * b) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have high : (h : ℝ) * (4 * k * b) ≤ 2 := by
    have e : (h : ℝ) - 1 < 1 / (4 * k * b) :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
    linarith [(lt_div_iff₀ (by positivity)).mp e]
  have hp : 0 < (h : ℝ) := by
    by_contra! bad
    linarith [mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ 4 * k * b by positivity)]
  choose pick near using orbit
  obtain ⟨i,j,hij,hjk,eq⟩ := repeat_index pick h
  have l : 1 ≤ ((j-i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
  have u : ((j-i : ℕ) : ℝ) ≤ k := by exact_mod_cast (show j-i ≤ k by omega)
  have sep : (h : ℝ) * b / 2 ≤ ‖z^(h*j) * x - z^(h*i) * x‖ := by
    rw [← sub_mul, norm_mul, hx, mul_one,
      show h*j = h*i + h*(j-i) by rw [← Nat.left_distrib, Nat.add_sub_of_le hij.le],
      pow_add, ← mul_sub_one, norm_mul, norm_pow, hz, one_pow, one_mul]
    apply le_trans _ (chord_lower hz (h*(j-i)) _)
    · rw [Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ h * b by positivity)]
    · rw [Nat.cast_mul]
      change (h : ℝ) * _ * b ≤ _
      linarith [mul_le_mul_of_nonneg_left u (show 0 ≤ h * b by positivity)]
  have bound (s : ℕ) (hs : s ≤ k) :
      ‖z^(h*s) * x - v (pick (h*s))‖ ^ 2 ≤ 2 * h * k * ε := by
    apply (near _).trans
    rw [Nat.cast_mul, ← mul_assoc]
    gcongr
  have p := bound i (hij.le.trans hjk)
  rw [eq] at p
  have tri := norm_sub_le (z^(h*j) * x - v (pick (h*j))) (z^(h*i) * x - v (pick (h*j)))
  rw [sub_sub_sub_cancel_right] at tri
  have sq := pow_le_pow_left₀ (by positivity) (sep.trans tri) 2
  have e : ((h : ℝ) * b / 2) ^ 2 ≤ 8 * h * k * ε := by
    linarith [bound j hjk, sq_nonneg
      (‖z^(h*j) * x - v (pick (h*j))‖ - ‖z^(h*i) * x - v (pick (h*j))‖)]
  have e' : (h : ℝ) * b ^ 2 ≤ 32 * k * ε := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  linarith [mul_le_mul_of_nonneg_right low pos.le,
    mul_le_mul_of_nonneg_left e' (Nat.cast_nonneg (α := ℝ) k)]


open Finset ComplexConjugate
variable {P : Fin k → Fin k → ℝ} {v : Fin k → ℂ}

/-- A row-stochastic operator with a normalized approximate eigenvector.
The unit-modulus hypothesis on z is given separately. -/
structure Approx (P : Fin k → Fin k → ℝ) (z : ℂ) (v : Fin k → ℂ) (ε : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1
  unit : ∀ i, ‖v i‖ ≤ 1
  residual : ∀ i, ‖z * v i - ∑ j, (P i j : ℂ) * v j‖ ≤ ε

private theorem project (a : Approx P z v ε) (i : Fin k) {y : ℂ} (hy : ‖y‖ = 1) :
    ∃ j, (z * v i * conj y).re ≤ (v j * conj y).re + ε := by
  let : Nonempty (Fin k) := ⟨i⟩
  obtain ⟨j, _, mx⟩ := exists_max_image univ (fun j => (v j * conj y).re) univ_nonempty
  have hav : ((∑ j, (P i j : ℂ) * v j) * conj y).re ≤ (v j * conj y).re := by
    rw [sum_mul, Complex.re_sum]
    calc
      _ ≤ ∑ s, P i s * (v j * conj y).re := by
        apply sum_le_sum
        intro s hs
        rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (mx s hs) (a.nonneg i s)
      _ = _ := by rw [← sum_mul, a.row, one_mul]
  have err := Complex.re_le_norm ((z * v i - ∑ j, (P i j : ℂ) * v j) * conj y)
  rw [norm_mul, Complex.norm_conj, hy, mul_one, sub_mul, Complex.sub_re] at err
  exact ⟨j, by linarith [a.residual i]⟩

/-- The orbit approximation is obtained by projecting one row at a time. -/
theorem orbit (a : Approx P z v ε) (hz : ‖z‖ = 1) (i : Fin k) (hi : ‖v i‖ = 1)
    (m : ℕ) : ∃ j, ‖z ^ m * v i - v j‖ ^ 2 ≤ 2 * m * ε := by
  have proj (n : ℕ) : ∃ j, 1 - n * ε ≤ (v j * conj (z^n * v i)).re := by
    induction n with
    | zero =>
      refine ⟨i, ?_⟩
      simp [Complex.mul_conj, ← Complex.sq_norm, hi]
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      obtain ⟨l,hl⟩ := project a j (y := z^(n+1) * v i) (by simp [norm_pow, hz, hi])
      have id : z * v j * conj (z^(n+1) * v i) = v j * conj (z^n * v i) := by
        rw [pow_succ', mul_assoc z (z^n), map_mul, mul_mul_mul_comm, Complex.mul_conj,
          ← Complex.sq_norm, hz]
        simp
      rw [id] at hl
      exact ⟨l, by push_cast; linarith⟩
  obtain ⟨j,hj⟩ := proj m
  refine ⟨j, ?_⟩
  rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm,
    ← Complex.sq_norm, norm_mul, norm_pow, hz, hi, one_pow]
  nlinarith [a.unit j, norm_nonneg (v j)]

/-- A small return at length ℓ forces a linear error bound at every multiple d. -/
theorem multiple (a : Approx P z v ε) (hz : ‖z‖ = 1) (i : Fin k) (hi : ‖v i‖ = 1)
    {ℓ d : ℕ} (small : 4 * k * ‖z ^ ℓ - 1‖ ≤ 1) (hd : ℓ ∣ d) :
    ‖z ^ d - 1‖ ≤ 128 * (k : ℝ) ^ 2 * d * ε := by
  have he : 0 ≤ ε := le_trans (norm_nonneg _) (a.residual i)
  have amp := amplify (Nat.zero_lt_of_lt i.isLt) (z := z^ℓ) (by simp [norm_pow, hz])
    (ε := ℓ * ε) (by positivity) small v hi (by
      intro m
      obtain ⟨j,h⟩ := orbit a hz i hi (ℓ*m)
      refine ⟨j, ?_⟩
      rw [← pow_mul]
      push_cast at h
      linarith)
  obtain ⟨q,rfl⟩ := hd
  rw [pow_mul, Nat.cast_mul]
  apply (chord_upper (by simp [norm_pow, hz] : ‖z ^ ℓ‖ = 1) q).trans
  linarith [mul_le_mul_of_nonneg_left amp (Nat.cast_nonneg (α := ℝ) q)]

/-- The one-row energy estimate used to choose a cheap cycle. -/
theorem energy (a : Approx P z v ε) (hz : ‖z‖ = 1) (i : Fin k) :
    ∑ j, P i j * ‖z * v i - v j‖ ^ 2 ≤
      (∑ j, P i j * ‖v j‖ ^ 2) - ‖v i‖ ^ 2 + 2 * ε := by
  let y := z * v i
  let u := ∑ j, (P i j : ℂ) * v j
  have hy : ‖y‖ = ‖v i‖ := by simp [y, hz]
  have err : ((y - u) * conj y).re ≤ ε := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, Complex.norm_conj, hy]
    exact (mul_le_of_le_one_right (norm_nonneg _) (a.unit i)).trans (a.residual i)
  rw [sub_mul, Complex.sub_re, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, hy] at err
  have expand : ∑ j, P i j * ‖z * v i - v j‖ ^ 2 =
      (∑ j, P i j * ‖v j‖ ^ 2) + (∑ j, P i j) * ‖v i‖ ^ 2 - 2 * (u * conj y).re := by
    unfold u
    rw [sum_mul, sum_mul, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    change P i j * ‖y - v j‖ ^ 2 = _
    rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm,
      ← Complex.sq_norm, hy, mul_assoc (P i j : ℂ), Complex.mul_re (P i j : ℂ),
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [expand, a.row]
  linarith

/-- The path need not follow positive transition probabilities.
Only the accumulated phase error and the initial amplitude enter. -/
theorem closed_walk (hz : ‖z‖ = 1) (w : ℕ → ℂ) (ℓ : ℕ) (hw : w ℓ = w 0)
    (amp : 1 / 2 ≤ ‖w 0‖)
    (cost : 8 * k * ∑ s ∈ range ℓ, ‖z * w s - w (s + 1)‖ ≤ 1) :
    4 * k * ‖z ^ ℓ - 1‖ ≤ 1 := by
  have step (n : ℕ) : ‖z^n * w 0 - w n‖ ≤ ∑ s ∈ range n, ‖z * w s - w (s + 1)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ', mul_assoc]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (z * w n) _).trans
      rw [← mul_sub, norm_mul, hz, one_mul]
      exact add_le_add_left ih _
  have h := step ℓ
  rw [hw, ← sub_one_mul, norm_mul] at h
  linarith [mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left amp (norm_nonneg _)).trans h) (Nat.cast_nonneg (α := ℝ) k)]

/-- Any one closed walk of the selected length meeting a high-amplitude
coordinate suffices. The multiple can be chosen after the list of lengths. -/
theorem from_cycle (a : Approx P z v ε) (hz : ‖z‖ = 1) (i : Fin k) (hi : ‖v i‖ = 1)
    {ℓ d : ℕ} (p : ℕ → Fin k) (hp : p ℓ = p 0) (amp : 1 / 2 ≤ ‖v (p 0)‖)
    (cost : 8 * k * ∑ s ∈ range ℓ, ‖z * v (p s) - v (p (s + 1))‖ ≤ 1)
    (hd : ℓ ∣ d) : ‖z ^ d - 1‖ ≤ 128 * (k : ℝ) ^ 2 * d * ε :=
  multiple a hz i hi (closed_walk hz (v ∘ p) ℓ (congrArg v hp) amp cost) hd

end Gill.Phase
