module
public import LeanSmallProblems.BlackHoles.RotationFloorPressureLimit

/-! # Quasi-multiplicative binary words and pressure
The words are joined with Fin.append. The overhead applies to each pair
of words separately and is independent of both lengths.
-/
@[expose] public section
noncomputable section
namespace RotationFloorPressureWord
open Filter Topology Finset Real

abbrev Word (n : ℕ) := Fin n → Bool

def Z (H : ∀ n, Word n → ℝ) (p : ℝ) (n : ℕ) : ℝ := ∑ w, H n w ^ p

def Quasi (H : ∀ n, Word n → ℝ) (K : ℝ) : Prop :=
  ∀ m n (u : Word m) (v : Word n),
    K⁻¹ * (H m u * H n v) ≤ H (m + n) (Fin.append u v) ∧
      H (m + n) (Fin.append u v) ≤ K * (H m u * H n v)

variable {H : ∀ n, Word n → ℝ} {K p : ℝ}

theorem positive (h : ∀ n w, 0 < H n w) (p : ℝ) (n : ℕ) : 0 < Z H p n :=
  sum_pos (fun w _ => rpow_pos_of_pos (h n w) p) univ_nonempty

theorem byPair (H : ∀ n, Word n → ℝ) (p : ℝ) (m n : ℕ) :
    Z H p (m + n) =
      ∑ u : Word m, ∑ v : Word n, H (m + n) (Fin.append u v) ^ p := by
  unfold Z
  rw [← (Fin.appendEquiv m n).sum_comp (fun w => H (m + n) w ^ p), Fintype.sum_prod_type]
  rfl

theorem pairBound (h : ∀ n w, 0 < H n w) (pk : 0 < K) (q : Quasi H K)
    (hp : 0 ≤ p) (m n : ℕ) (u : Word m) (v : Word n) :
    (K ^ p)⁻¹ * (H m u ^ p * H n v ^ p) ≤ H (m + n) (Fin.append u v) ^ p ∧
      H (m + n) (Fin.append u v) ^ p ≤ K ^ p * (H m u ^ p * H n v ^ p) := by
  have ab := mul_pos (h m u) (h n v)
  have lower := rpow_le_rpow (mul_pos (inv_pos.mpr pk) ab).le (q m n u v).1 hp
  have upper := rpow_le_rpow (h _ _).le (q m n u v).2 hp
  rw [mul_rpow (inv_pos.mpr pk).le ab.le, inv_rpow pk.le,
    mul_rpow (h _ _).le (h _ _).le] at lower
  rw [mul_rpow pk.le ab.le, mul_rpow (h _ _).le (h _ _).le] at upper
  exact ⟨lower, upper⟩

theorem quasiSum (h : ∀ n w, 0 < H n w) (pk : 0 < K) (q : Quasi H K)
    (hp : 0 ≤ p) (m n : ℕ) :
    (K ^ p)⁻¹ * (Z H p m * Z H p n) ≤ Z H p (m + n) ∧
      Z H p (m + n) ≤ K ^ p * (Z H p m * Z H p n) := by
  rw [byPair]
  unfold Z
  rw [sum_mul_sum]
  simp only [Finset.mul_sum]
  exact ⟨sum_le_sum fun u _ => sum_le_sum fun v _ => (pairBound h pk q hp m n u v).1,
    sum_le_sum fun u _ => sum_le_sum fun v _ => (pairBound h pk q hp m n u v).2⟩

theorem logDefect (h : ∀ n w, 0 < H n w) (pk : 0 < K) (q : Quasi H K)
    (hp : 0 ≤ p) (m n : ℕ) :
    |log (Z H p (m + n)) - log (Z H p m) - log (Z H p n)| ≤ p * log K := by
  have z := positive h p
  have k := rpow_pos_of_pos pk p
  have ab := mul_pos (z m) (z n)
  obtain ⟨lo, hi⟩ := quasiSum h pk q hp m n
  have left := log_le_log (mul_pos (inv_pos.mpr k) ab) lo
  have right := log_le_log (z _) hi
  rw [log_mul (inv_pos.mpr k).ne' ab.ne', log_inv, log_rpow pk,
    log_mul (z m).ne' (z n).ne'] at left
  rw [log_mul k.ne' ab.ne', log_rpow pk, log_mul (z m).ne' (z n).ne'] at right
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- All lengths, including the empty word, are controlled by the same K.
The pressure sign decides convergence at the chosen exponent. -/
theorem pressure (h : ∀ n w, 0 < H n w) (pk : 0 < K) (q : Quasi H K)
    (hp : 0 ≤ p) :
    ∃ P : ℝ, Tendsto (fun n => log (Z H p n) / (n : ℝ)) atTop (𝓝 P) ∧
      (∀ n : ℕ, |log (Z H p n) - n * P| ≤ p * log K) ∧
      (Summable (Z H p) ↔ P < 0) := by
  obtain ⟨P, conv, bd⟩ := RotationFloorPressureLimit.pressure
    (f := fun n => log (Z H p n)) (logDefect h pk q hp)
  refine ⟨P, conv, bd, ?_⟩
  simpa only [exp_log (positive h p _)] using RotationFloorPressureLimit.summableIff bd

theorem levelContinuous (h : ∀ n w, 0 < H n w) (n : ℕ) :
    Continuous (fun x : ℝ => Z H x n) :=
  continuous_finsetSum univ fun w _ => Real.continuous_const_rpow (h n w).ne'

theorem atZero (h : ∀ n w, 0 < H n w) (pk : 0 < K) (q : Quasi H K)
    (hp : 0 ≤ p)
    (zero : Tendsto (fun n => log (Z H p n) / (n : ℝ)) atTop (𝓝 0)) (n : ℕ) :
    (K ^ p)⁻¹ ≤ Z H p n ∧ Z H p n ≤ K ^ p := by
  obtain ⟨P, conv, bd, _⟩ := pressure h pk q hp
  have eq : P = 0 := tendsto_nhds_unique conv zero
  have a := bd n
  rw [eq, mul_zero, sub_zero] at a
  have k := rpow_pos_of_pos pk p
  have z := positive h p n
  rw [← log_le_log_iff (inv_pos.mpr k) z, ← log_le_log_iff z k, log_inv, log_rpow pk]
  exact abs_le.mp a

end RotationFloorPressureWord
