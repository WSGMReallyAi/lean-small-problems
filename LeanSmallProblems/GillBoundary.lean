module

public import LeanSmallProblems.GillPower
public import Mathlib.Analysis.Real.Sqrt

/-! Moving the two-run boundary in both directions gives a quadratic gap bound. -/

@[expose] public section
noncomputable section
namespace Gill.Power
open Matrix Finset List
variable {k n d s : ℕ} {A : Type} {a b : A} {δ : ℝ}

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

private def diff (T : Mat k) (s d : ℕ) := T ^ (s + d) - T ^ s

private theorem second (T : Mat k) (s d i j : ℕ) (h : i + j = s) :
    diff T i d * diff T j d = T ^ (s + d + d) - T ^ (s + d) - (T ^ (s + d) - T ^ s) := by
  unfold diff
  rw [sub_mul, mul_sub, mul_sub, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
    show i + d + (j + d) = s + d + d by omega, show i + d + j = s + d by omega,
    show i + (j + d) = s + d by omega, h]

private theorem combine (T U : Mat k) (s d i j : ℕ) (h : i + j = s) :
    (T ^ (s + d + d) * U ^ s + T ^ s * U ^ (s + d + d) -
      T ^ (s + d) * U ^ (s + d) - T ^ (s + d) * U ^ (s + d)) =
    diff T i d * diff T j d * U ^ s + T ^ s * (diff U i d * diff U j d) -
      diff T s d * diff U s d - diff T s d * diff U s d := by
  rw [second T s d i j h, second U s d i j h]
  simp only [diff, sub_mul, mul_sub]
  abel

private def Budget (T : Mat k) (d t : ℕ) (E : ℝ) :=
  ∀ s, t ≤ s → ∀ v, ‖diff T s d *ᵥ v‖ ≤ E * ‖v‖

private theorem quadratic {P Q : Fin k → Fin k → ℝ} (p : Stoch P) (q : Stoch Q)
    {E : ℝ} (he : 0 ≤ E) (u : Budget (mat P) d (s / 2) E) (w : Budget (mat Q) d (s / 2) E)
    (v : Fin k → ℂ) (hv : ‖v‖ ≤ 1) :
    let T := mat P
    let U := mat Q
    ‖(T ^ (s + d + d) * U ^ s + T ^ s * U ^ (s + d + d) -
      T ^ (s + d) * U ^ (s + d) - T ^ (s + d) * U ^ (s + d)) *ᵥ v‖ ≤
      4 * E ^ 2 := by
  let i := s / 2
  let j := s - i
  have hij : i ≤ j := by unfold j i; omega
  have his : i ≤ s := by unfold i; omega
  have twice {X Y : Mat k} {x : Fin k → ℂ} (h : ∀ y, ‖X *ᵥ y‖ ≤ E * ‖y‖)
      (g : ∀ y, ‖Y *ᵥ y‖ ≤ E * ‖y‖) (hx : ‖x‖ ≤ 1) :
      ‖(X * Y) *ᵥ x‖ ≤ E ^ 2 := by
    rw [← mulVec_mulVec, sq]
    exact (h _).trans (mul_le_mul_of_nonneg_left
      ((g x).trans (mul_le_of_le_one_right he hx)) he)
  have f := twice (u i le_rfl) (u j hij) ((power_contract q s v).trans hv)
  have g := (power_contract p s _).trans (twice (w i le_rfl) (w j hij) hv)
  have h := twice (u s his) (w s his) hv
  dsimp only
  rw [combine _ _ s d i j (by omega), sub_mulVec, sub_mulVec, add_mulVec,
    ← mulVec_mulVec _ (_ * _) (mat Q ^ s), ← mulVec_mulVec _ (mat P ^ s)]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) h).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) h) le_rfl).trans
  linarith

private def vec (M : PFA A k) : Fin k → ℂ := fun i => M.accept i

private theorem back (M : PFA A k) (a : A) (n : ℕ) (w : List A) :
    (fun i => (M.back (replicate n a ++ w) i : ℂ)) =
    mat (M.P a) ^ n *ᵥ (fun i => (M.back w i : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih, replicate_succ, cons_append]
    funext i
    simp [PFA.back, mat, mulVec, dotProduct]

private def weigh (M : PFA A k) (v : Fin k → ℂ) := ∑ i, (M.start i : ℂ) * v i

private theorem score (M : PFA A k) (a b : A) (r u : ℕ) :
    (M.score (replicate r a ++ replicate u b) : ℂ) =
      weigh M ((mat (M.P a) ^ r * mat (M.P b) ^ u) *ᵥ vec M) := by
  have last := back M b u []
  rw [append_nil] at last
  rw [← mulVec_mulVec]
  unfold vec
  change _ = weigh M (mat (M.P a) ^ r *ᵥ
    (mat (M.P b) ^ u *ᵥ (fun i => (M.back [] i : ℂ))))
  rw [← last, ← back]
  simp [PFA.score, PFA.run_eq, weigh]

private theorem weigh_le (M : PFA A k) (v : Fin k → ℂ) : ‖weigh M v‖ ≤ ‖v‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, M.start i * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (M.nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (M.nonneg i)
    _ = _ := by rw [← sum_mul, M.total, one_mul]

private theorem gap (M : PFA A k) (ab : a ≠ b) (pd : 0 < d)
    (win : M.Wins (replicate (s + d) a ++ replicate (s + d) b) δ)
    {E : ℝ} (he : 0 ≤ E)
    (u : Budget (mat (M.P a)) d (s / 2) E) (w : Budget (mat (M.P b)) d (s / 2) E) :
    2 * δ < 4 * E ^ 2 := by
  classical
  let r := fun i j => replicate i a ++ replicate j b
  have ne (i j : ℕ) (h : i ≠ s + d) : r i j ≠ r (s + d) (s + d) := by
    intro eq
    have cnt := congrArg (count a) eq
    apply h
    simpa [r, count_replicate, ab.symm] using cnt
  have pos := win (r (s + d + d) s) (by simp [r]; omega) (ne _ _ (by omega))
  have neg := win (r s (s + d + d)) (by simp [r]; omega) (ne _ _ (by omega))
  let x := M.score (r (s + d + d) s) + M.score (r s (s + d + d)) -
    M.score (r (s + d) (s + d)) - M.score (r (s + d) (s + d))
  have h : 2 * δ < ‖(x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply lt_of_lt_of_le _ (neg_le_abs _)
    unfold x r at *
    linarith
  have unit : ‖vec M‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rcases M.binary i with z | z <;> simp [vec, z]
  have hq := quadratic (s := s) ⟨M.pos a,M.row a⟩ ⟨M.pos b,M.row b⟩ he u w (vec M) unit
  apply h.trans_le
  apply le_trans _ ((weigh_le M _).trans hq)
  simp only [x, r, Complex.ofReal_sub, Complex.ofReal_add, score, sub_mulVec, add_mulVec,
    weigh, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  exact le_rfl

private theorem shrink {T : Mat k} (d t : ℕ)
    (h : ∀ (r : ℕ) (v : Fin k → ℂ), ‖(T ^ r * (T ^ d - 1)) *ᵥ v‖ ≤
      16386 * (k : ℝ) ^ 7 * d / (r + 1) * ‖v‖) :
    Budget T d t (16386 * (k : ℝ) ^ 7 * d / (t + 1)) := by
  intro r hr v
  unfold diff
  have hh := h r v
  rw [mul_sub, mul_one, ← pow_add] at hh
  exact hh.trans (by gcongr)

private theorem scale (hd : 0 ≤ δ) (s d k : ℕ) (h : d ≤ s)
    (g : 2 * δ < 4 * (16386 * (k : ℝ) ^ 7 * d / (↑(s / 2 : ℕ) + 1)) ^ 2) :
    (↑(s + d) : ℝ) * Real.sqrt δ ≤ 100000 * (k : ℝ) ^ 7 * d := by
  let t : ℝ := ↑(s / 2 : ℕ) + 1
  have pt : 0 < t := by unfold t; positivity
  have le : (↑(s + d) : ℝ) ≤ 4 * t := by
    unfold t
    exact_mod_cast (show s + d ≤ 4 * (s / 2 + 1) by omega)
  change 2 * δ < 4 * (_ / t) ^ 2 at g
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at g
  apply (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg δ)).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hd]
  linarith [sq_nonneg ((k : ℝ) ^ 7 * d)]

/-- A finite, gap - uniform constraint for any winning machine. -/
theorem boundary (ab : a ≠ b) (hd : 0 ≤ δ) (hu : δ < 1)
    (h : Can k (replicate n a ++ replicate n b) δ) :
    ∃ L : Multiset ℕ, L.sum ≤ 2 * k ∧ 0 < L.lcm ∧
      n * Real.sqrt δ ≤ 100000 * (k : ℝ) ^ 7 * L.lcm := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => no_zero (e ▸ h)
  obtain ⟨M, win⟩ := h
  obtain ⟨X,sx,px,ax⟩ := common_period (P := M.P a) ⟨M.pos a,M.row a⟩ hk
  obtain ⟨Y,sy,py,ay⟩ := common_period (P := M.P b) ⟨M.pos b,M.row b⟩ hk
  let d := Nat.lcm X.lcm Y.lcm
  have pd : 0 < d := Nat.lcm_pos px py
  refine ⟨X + Y, by rw [Multiset.sum_add]; omega, ?_⟩
  rw [Multiset.lcm_add, lcm_eq_nat_lcm]
  refine ⟨pd, ?_⟩
  by_cases large : n < 2 * d
  · have le : Real.sqrt δ ≤ 1 := by
      nlinarith [Real.sq_sqrt hd]
    have kl : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have nl : (n : ℝ) ≤ 2 * d := by exact_mod_cast large.le
    change _ ≤ 100000 * (k : ℝ) ^ 7 * d
    apply (mul_le_of_le_one_right (Nat.cast_nonneg n) le).trans
    exact nl.trans (mul_le_mul_of_nonneg_right
      (by linarith [one_le_pow₀ (n := 7) kl]) (by positivity))
  let s := n - d
  have sum : n = s + d := by unfold s; omega
  rw [sum] at win ⊢
  exact scale hd s d k (by omega) (gap M ab pd win (by positivity)
    (shrink d (s / 2) (ax d (Nat.dvd_lcm_left ..) pd))
    (shrink d (s / 2) (ay d (Nat.dvd_lcm_right ..) pd)))

end Gill.Power
