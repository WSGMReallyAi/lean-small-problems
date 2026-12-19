module

public import LeanSmallProblems.GillPeriod

/-! Landau's permutation-order bound for fixed-gap recognition of two runs. -/

@[expose] public section
noncomputable section
namespace Gill
open Finset List
variable {A : Type} {k m N : ℕ} {a b : A} {δ R : ℝ}

private theorem lift_gap (M : PFA A k) (u : List A) {v w : List A} {ε : ℝ}
    (h : ∀ i, M.back v i ≤ M.back w i + ε) :
    M.score (u ++ v) ≤ M.score (u ++ w) + ε := by
  have aux (l : List A) (i : Fin k) :
      M.back (l ++ v) i ≤ M.back (l ++ w) i + ε := by
    induction l generalizing i with
    | nil => exact h i
    | cons d l ih =>
      simp only [cons_append, PFA.back]
      have hh := sum_le_sum (s := univ) fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (M.pos d i j)
      simpa only [mul_add, sum_add_distrib, ← sum_mul, M.row, one_mul] using hh
  unfold PFA.score
  rw [PFA.run_eq, PFA.run_eq]
  have hh := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (aux u i) (M.nonneg i)
  simpa only [mul_add, sum_add_distrib, ← sum_mul, M.total, one_mul] using hh

private theorem shift (M : PFA A k) (a : A) (v : List A)
    (N : ℕ) (hδ : 0 < δ) (hr : 0 < R) (scale : 3 * k + 1 ≤ R * (δ / 2) ^ 2) :
    ∃ L : Multiset ℕ, L.sum ≤ k ∧ 0 < L.lcm ∧
    ∀ d : ℕ, L.lcm ∣ d → k + d ≤ N →
    4 * k * ((k : ℝ) + d)^2 * R^2 < N →
    ∀ u, M.score (u ++ (replicate (N+k+d) a ++ v)) ≤
      M.score (u ++ (replicate (N+k) a ++ v)) + δ / 2 ∧
      M.score (u ++ (replicate (N+k) a ++ v)) ≤
      M.score (u ++ (replicate (N+k+d) a ++ v)) + δ / 2 := by
  let x := fun t => M.back (replicate t a ++ v)
  have hx (t : ℕ) : x (t + 1) = Period.avg M a (x t) := by
    funext i
    simp only [x, replicate_succ, cons_append, PFA.back, Period.avg]
  obtain ⟨L, sz, pos, per⟩ := Period.approx M a x hx (fun _ => M.back_unit _) N (N+N) R hr.le
  refine ⟨L, sz, pos, fun d hd hN big u => ?_⟩
  have diff (i : Fin k) : (x (N+k+d) i - x (N+k) i)^2 ≤ (δ / 2) ^ 2 := by
    have hh := per d hd (by omega) i
    push_cast at hh
    have npos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) big
    apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) * R by positivity)
    linarith only [hh, big, mul_le_mul_of_nonneg_left scale npos.le]
  constructor <;> apply lift_gap <;> intro i
  · change x (N+k+d) i ≤ x (N+k) i + δ / 2
    nlinarith [diff i]
  · change x (N+k) i ≤ x (N+k+d) i + δ / 2
    nlinarith [diff i]

/-- For fixed δ, choose R = 4(3k+1)/δ². The two multisets are cycle lengths,
so their least common multiple is at most Landau's g(2k). -/
theorem landau (ab : a ≠ b) (hδ : 0 < δ) (hr : 0 < R) (scale : 3 * k + 1 ≤ R * (δ / 2) ^ 2)
    (h : Can k (replicate m a ++ replicate m b) δ) :
    ∃ L : Multiset ℕ, L.sum ≤ 2*k ∧ 0 < L.lcm ∧
      (m : ℝ) ≤ 2 * (k + (L.lcm : ℝ)) + 8 * k * ((k : ℝ) + L.lcm)^2 * R^2 := by
  classical
  obtain ⟨M, win⟩ := h
  let N := m / 2
  obtain ⟨X, sx, px, ax⟩ := shift M a (replicate m b) N hδ hr scale
  obtain ⟨Y, sy, py, by'⟩ := shift M b [] N hδ hr scale
  let d := Nat.lcm X.lcm Y.lcm
  have pd : 0 < d := Nat.lcm_pos px py
  refine ⟨X + Y, by rw [Multiset.sum_add]; omega, ?_, ?_⟩
  · rwa [Multiset.lcm_add, lcm_eq_nat_lcm]
  rw [Multiset.lcm_add, lcm_eq_nat_lcm]
  change (m : ℝ) ≤ 2 * (k + (d : ℝ)) + 8 * k * ((k : ℝ) + d)^2 * R^2
  by_contra! bad
  have hN : k + d ≤ N := by
    have le : 2 * (k + (d : ℝ)) < m :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) bad
    have : 2 * (k + d) < m := by exact_mod_cast le
    omega
  have large : 4 * k * ((k : ℝ) + d)^2 * R^2 < N := by
    have : (m : ℝ) ≤ 2 * N + 1 := by exact_mod_cast (show m ≤ 2 * N + 1 by omega)
    have : (1 : ℝ) ≤ d := by exact_mod_cast pd
    have : (k + (d : ℝ)) ≤ N := by exact_mod_cast hN
    linarith
  let r := m - (N+k)
  let s := m - (N+k+d)
  have hx := (ax d (Nat.dvd_lcm_left _ _) hN large (replicate r a)).2
  have hy := (by' d (Nat.dvd_lcm_right _ _) hN large
    (replicate (m+d) a ++ replicate s b)).1
  have eq1 : r + (N+k) = m := by omega
  have eq2 : r + (N+k+d) = m+d := by omega
  have eq3 : s + (N+k+d) = m := by omega
  have eq4 : s + (N+k) = m-d := by omega
  rw [← append_assoc, ← append_assoc, ← replicate_add, ← replicate_add, eq1, eq2] at hx
  simp only [append_nil, append_assoc, ← replicate_add, eq3, eq4] at hy
  have hn : replicate (m+d) a ++ replicate (m-d) b ≠ replicate m a ++ replicate m b := by
    intro eq
    have cnt := congrArg (count a) eq
    simp [count_replicate, ab.symm] at cnt
    omega
  have hw := win (replicate (m+d) a ++ replicate (m-d) b) (by simp; omega) hn
  linarith

end Gill
