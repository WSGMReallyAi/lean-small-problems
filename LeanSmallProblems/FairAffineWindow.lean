module

public import LeanSmallProblems.FairAffineDual
import Mathlib.Tactic.Linarith

/-! For fixed k the optimal budget coefficient is already cut off by
a finite population whenever a is strictly below the density. -/
@[expose] public section
namespace FairMany.Affine
open Set
variable {a c : ℝ} {n k : ℕ}

def slice (k : ℕ) (a c : ℝ) :=
  ∀ n m : ℕ, 0 < n → (m : ℝ) ≤ a * n + c * k → Universal n m k

theorem slice_iff : slice k a c ↔
    ∀ n : ℕ, 2 ≤ n → a * n + c * k < (firstBad n k : ℝ) := by
  constructor
  · intro p n hn
    exact lt_of_not_ge fun h ↦ firstBad_fails hn (p n _ (by omega) h)
  intro h n m hn b
  by_cases ne : 2 ≤ n
  · exact (universal_iff_lt ne).mpr (Nat.cast_lt.mp (b.trans_lt (h n ne)))
  rw [show n = 1 by omega]
  exact universal_one

theorem joint_slices : fair a c ↔ ∀ k : ℕ, 0 < k → slice k a c :=
  ⟨fun h k hk n m hn b ↦ h n m k hn hk b,fun h n m k hn hk ↦ h k hk n m hn⟩

noncomputable def rate (k : ℕ) (a : ℝ) (n : ℕ) := ((firstBad n k : ℝ) - a * n) / k

theorem window (hk : 0 < k) {b z : ℝ} (hb : a < b)
    (low : ∀ i : ℕ, 2 ≤ i → b * i + z ≤ (firstBad i k : ℝ)) :
    ∃ n : ℕ, 2 ≤ n ∧ (b - a) * n + z ≤ 4 * k + 4 - 2 * a ∧
      ∀ c : ℝ, slice k a c ↔ c < rate k a n := by
  classical
  let S : Set ℕ := {i | 2 ≤ i ∧ (b - a) * i + z ≤ 4 * k + 4 - 2 * a}
  have two : 2 ∈ S := by
    have h := low 2 le_rfl
    rw [firstBad_two hk] at h
    push_cast at h
    exact ⟨le_rfl,by push_cast; linarith⟩
  have fin : S.Finite := by
    obtain ⟨M,h⟩ := exists_nat_gt ((4 * k + 4 - 2 * a - z) / (b - a))
    rw [div_lt_iff₀ (sub_pos.mpr hb)] at h
    apply (finite_Iio M).subset
    intro i p
    by_contra e
    have t := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_of_not_gt e : M ≤ i) : (M : ℝ) ≤ i) (sub_nonneg.mpr hb.le)
    linarith [p.2]
  let f (i : ℕ) := (firstBad i k : ℝ) - a * i
  obtain ⟨n,p,e⟩ := Set.Finite.exists_minimalFor f S fin ⟨2,two⟩
  have best (i) (h : i ∈ S) : f n ≤ f i :=
    le_of_not_gt fun g ↦ g.not_ge (e (j := i) h g.le)
  refine ⟨n,p.1,p.2,fun c ↦ ?_⟩
  rw [slice_iff,rate,lt_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
  constructor
  · intro l; linarith [l n p.1]
  intro l i hi
  have w : f n ≤ f i := by
    by_cases h : i ∈ S
    · exact best _ h
    apply (best 2 two).trans
    have j : 4 * k + 4 - 2 * a < (b - a) * i + z :=
      lt_of_not_ge fun g ↦ h ⟨hi,g⟩
    unfold f
    rw [firstBad_two hk]
    push_cast
    linarith [low i hi]
  unfold f at w
  linarith

theorem density_window (hk : 0 < k) (h : a < density k) :
    ∃ n : ℕ, 2 ≤ n ∧ (density k - a) * n + 0 ≤ 4 * k + 4 - 2 * a ∧
      ∀ c : ℝ, slice k a c ↔ c < rate k a n := by
  apply window hk h
  intro i hi
  rw [add_zero]
  exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < i) : (0 : ℝ) < i)).mp (density_le hi)

theorem explicit_window (hk : 0 < k) (h : a < 1) :
    ∃ n : ℕ, 2 ≤ n ∧ (1 - a) * n ≤ 3 * k + 2 - 2 * a ∧
      ∀ c : ℝ, slice k a c ↔ c < rate k a n := by
  obtain ⟨n,hn,b,q⟩ := window (z := k + 2) hk h (by
    intro i hi
    have t := (universal_iff_lt hi).mp (small_surplus (by omega) hk le_rfl)
    rw [one_mul,← add_assoc]
    exact_mod_cast (by omega : i + k + 2 ≤ firstBad i k))
  exact ⟨n,hn,by linarith,q⟩

theorem above (h : density k < a) (hc : 0 ≤ c) : ¬ slice k a c := by
  intro p
  apply h.not_ge
  rw [density_iff]
  intro i hi m le
  exact p i m (by omega) (le.le.trans (le_add_of_nonneg_right
    (mul_nonneg hc (Nat.cast_nonneg _))))

/-- At rational population weights no limiting contact is needed:
the scaled margins are natural numbers. Includes the original a = 1. -/
theorem rational_window (hk : 0 < k) (p q : ℕ) (hq : 0 < q)
    (safe : slice k ((p : ℝ) / q) 0) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ c : ℝ, slice k ((p : ℝ) / q) c ↔ c < rate k ((p : ℝ) / q) n := by
  let f i := q * firstBad i k - p * i
  have pos (i : ℕ) (hi : 2 ≤ i) : p * i < q * firstBad i k := by
    have e := (slice_iff.mp safe) i hi
    rw [zero_mul,add_zero,div_mul_eq_mul_div,div_lt_iff₀
      (by exact_mod_cast hq : (0 : ℝ) < q),mul_comm _ (q : ℝ)] at e
    exact_mod_cast e
  let S := f '' Ici 2
  have ne : S.Nonempty := ⟨_,2,by simp,rfl⟩
  obtain ⟨n,h,e⟩ := Nat.sInf_mem ne
  change 2 ≤ n at h
  refine ⟨n,h,fun c ↦ ?_⟩
  rw [slice_iff,rate,lt_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
  constructor
  · intro w; linarith [w n h]
  intro w i hi
  have d : f n ≤ f i := e.le.trans (Nat.sInf_le (s := S) ⟨i,hi,rfl⟩)
  unfold f at d
  have l := pos n h
  have r := pos i hi
  have g : (q : ℝ) * firstBad n k + p * (i : ℝ) ≤ q * (firstBad i k : ℝ) + p * (n : ℝ) :=
    by exact_mod_cast (by omega : q * firstBad n k + p * i ≤ q * firstBad i k + p * n)
  have y : (0 : ℝ) < q := by exact_mod_cast hq
  have a := mul_lt_mul_of_pos_left w y
  apply lt_of_mul_lt_mul_left _ y.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ y.ne']
  rw [mul_sub,← mul_assoc (q : ℝ) ((p : ℝ) / q),mul_div_cancel₀ _ y.ne'] at a
  linarith

theorem original_window (hk : 0 < k) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ c : ℝ, slice k 1 c ↔ c < rate k 1 n := by
  have h : slice k 1 0 := by
    intro i m hi b
    simp at b
    exact small_surplus hi hk (by omega)
  simpa using rational_window hk 1 1 (by omega) (by simpa using h)

end FairMany.Affine
