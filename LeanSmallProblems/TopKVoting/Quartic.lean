module

public import LeanSmallProblems.TopKVoting.Nonpolar
public import LeanSmallProblems.TopKVoting.WeightedVote
public import LeanSmallProblems.TopKVoting.Scale

/-! # Equalizing all four attacks at a quartic root -/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Quartic
open Nonpolar

variable {k n : ℕ} {L D : ℝ}

def poly (x : ℝ) := x ^ 4 + 2 * x ^ 3 + x ^ 2 - 3 * x - 4

theorem root : ∃ L ∈ Set.Icc (1.24030226 : ℝ) 1.24030227, poly L = 0 := by
  apply intermediate_value_Icc (by norm_num : (1.24030226 : ℝ) ≤ 1.24030227)
    (show ContinuousOn poly _ by unfold poly; fun_prop)
  norm_num [poly, Set.mem_Icc]

def rep : Fin 4 → Voters :=
  ![.inl 0, .inr (.inl 0), .inr (.inr (.inl 0)), .inr (.inr (.inr 0))]

def weights (x : ℝ) : Fin 4 → ℝ :=
  ![1, 1 + x - x^2, 1 + x - x^3, x^3 + x^2 - x - 2]

lemma pos (hl : 1.24 ≤ L) (hu : L ≤ 1.241) (i : Fin 4) : 0 < weights L i := by
  have h : 0 ≤ L := by linarith
  have h₁ := pow_le_pow_left₀ h hu 2
  have h₂ := pow_le_pow_left₀ h hu 3
  have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.24) hl 2
  have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.24) hl 3
  fin_cases i <;> norm_num [weights] <;> linarith

lemma total (a b c d p : Point) :
    ∑ i, weights L i * dist (seats a b c d (rep i)) p =
    dist a p + (1 + L - L^2) * dist b p + (1 + L - L^3) * dist c p +
    (L^3 + L^2 - L - 2) * dist d p := by
  simp [Fin.sum_univ_succ, weights, rep, seats, add_assoc]

theorem failure (h : k + 3 ≤ n) (hl : 1.24 ≤ L) (hu : L ≤ 1.241) (eq : poly L = 0)
    (hd : D < 1 + 2 * L) : ¬ Stride.Weighted (k + 3) (n + 3) D := by
  intro bound
  obtain ⟨w, hw⟩ := bound (Fin 4) (fun i => report h (rep i)) (weights L)
    (fun i => (pos hl hu i).le)
  unfold poly at eq
  have hb := pos hl hu 1
  have hc := pos hl hu 2
  have he := pos hl hu 3
  norm_num [weights] at hb hc he
  cases w using Fin.cases with
  | zero =>
    have q := hw Point (fun i => va (rep i)) (ua n) (fun i => alignedA h (rep i))
      (0 : Fin (n + 2)).succ
    simp only [va, total] at q
    norm_num [ua, places, Prod.dist_eq, Real.dist_eq] at q
    linarith
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      have q := hw Point (fun i => vb (rep i)) (ub n) (fun i => alignedB h (rep i)) 0
      simp only [vb, total] at q
      norm_num [ub, places, Prod.dist_eq, Real.dist_eq] at q
      linarith [mul_lt_mul_of_pos_right hd (show 0 < L by linarith)]
    | succ l =>
      cases l using Fin.cases with
      | zero =>
        have q := hw Point (fun i => vc (rep i)) (uc n) (fun i => alignedC h (rep i))
          (0 : Fin (n + 2)).succ
        simp only [uc, places, Fin.cons_succ, Fin.cons_zero] at q
        simp only [vc, total] at q
        norm_num [Prod.dist_eq, Real.dist_eq] at q
        linarith [mul_lt_mul_of_pos_right hd (show 0 < L^2 by positivity)]
      | succ e =>
        have q := hw Point (fun i => vd (rep i)) (ud n) (fun i => alignedD h (rep i))
          (0 : Fin (n + 1)).succ.succ
        simp only [ud, places, Fin.cons_succ, Fin.cons_zero] at q
        simp only [vd, total] at q
        norm_num [Prod.dist_eq, Real.dist_eq] at q
        linarith [mul_lt_mul_of_pos_right hd (show 0 < L^3 + L^2 - 1 by linarith)]

theorem finite [NeZero n] (hk : 3 ≤ k) (hkn : k + 3 ≤ n) (hl : 1.24 ≤ L)
    (hu : L ≤ 1.241) (eq : poly L = 0) : ENNReal.ofReal (1 + 2 * L) ≤ Paper.W k n := by
  by_cases ht : Paper.W k n = ⊤
  · simp [ht]
  have hd : 1 ≤ (Paper.W k n).toReal := by
    simpa using ENNReal.toReal_mono ht (Scale.one_le (by omega : k ≤ n))
  have hw := (Stride.weighted_iff hd).mpr (ENNReal.ofReal_toReal ht).ge
  apply le_trans _ (ENNReal.ofReal_toReal ht).le
  apply ENNReal.ofReal_le_ofReal
  by_contra! hc
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  exact failure (by omega : i + 3 ≤ j) hl hu eq hc hw

theorem envelope [NeZero n] (hk : 1 ≤ k) (hkn : k < n) (hl : 1.24 ≤ L)
    (hu : L ≤ 1.241) (eq : poly L = 0) :
    ENNReal.ofReal (1 + 2 * L) ≤ Scale.envelope false k n := by
  apply le_iSup_of_le 3
  unfold Scale.multiple
  rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0)]
  exact finite (by omega) (by omega) hl hu eq

theorem right_lower [NeZero n] (hk : 1 ≤ k) (hkn : k < n) :
    ENNReal.ofReal 3.48060452 ≤ Scale.envelope false k n := by
  obtain ⟨L,⟨hl,hu⟩,eq⟩ := root
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith : 3.48060452 ≤ 1 + 2 * L))
    (envelope hk hkn (by linarith) (by linarith) eq)

end TopKVoting.Quartic
