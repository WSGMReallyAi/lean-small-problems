module
public import LeanSmallProblems.BlackHoles.RotationFacePool

/-! # Exact parameter range for a scalar diagonal Gram matrix

The constant test vector attains equality in the Cauchy bound, so the
quadratic condition on all vectors has an exact scalar equivalent.
-/
@[expose] public section
noncomputable section
namespace RotationVectorRange

def pick (n d : ℝ) : ℝ := min 2 (1 + d / n)

def admissible (n d a : ℝ) : Prop :=
  0 < a ∧ a ≤ 2 ∧ d ≤ 2 + a ∧ a ≤ 1 + d / n

theorem rangeIff {n d : ℝ} (hn : 2 ≤ n) (hd : 0 ≤ d) :
    admissible n d (pick n d) ↔ d ≤ min 4 (3 * n / (n - 1)) := by
  have pn : 0 < n := by linarith
  have pm : 0 < n - 1 := by linarith
  have second : d - 2 ≤ 1 + d / n ↔ d ≤ 3 * n / (n - 1) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ pn, le_div_iff₀ pm]
    constructor <;> intro h <;> linarith only [h]
  have pos : 0 < min 2 (1 + d / n) := lt_min (by norm_num) (by positivity)
  unfold admissible
  simp only [pos, true_and, pick, min_le_left, min_le_right, and_true]
  rw [← sub_le_iff_le_add', le_min_iff, second, le_min_iff]
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨by linarith, k⟩

theorem existsIff {n d : ℝ} (hn : 2 ≤ n) (hd : 0 ≤ d) :
    (∃ a, admissible n d a) ↔ d ≤ min 4 (3 * n / (n - 1)) := by
  rw [← rangeIff hn hd]
  constructor
  · rintro ⟨a, ha, ua, low, top⟩
    have le : a ≤ pick n d := le_min ua top
    exact ⟨ha.trans_le le, min_le_left .., low.trans (by linarith), min_le_right ..⟩
  · exact fun h => ⟨_, h⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : ι → ι → ℝ} {a d : ℝ}

theorem diagonal (diag : ∀ i j, G i j = if i = j then d else 0) (u : ι → ℝ) :
    (∑ i, ∑ j, G i j * u i * u j) = d * ∑ i, u i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [diag, ite_mul, sq, mul_assoc]

/-- The bound is valid for arbitrary signed entries of the test vector. -/
theorem quadratic (diag : ∀ i j, G i j = if i = j then d else 0)
    (hn : 0 < (Fintype.card ι : ℝ)) (hd : 0 ≤ d)
    (ha : a ≤ 1 + d / (Fintype.card ι : ℝ)) (u : ι → ℝ) :
    (a - 1) * (∑ i, u i) ^ 2 ≤ ∑ i, ∑ j, G i j * u i * u j := by
  have cs : (∑ i, u i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, u i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) u
  rw [diagonal diag]
  calc
    _ ≤ d / (Fintype.card ι : ℝ) * (∑ i, u i) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ d / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ∑ i, u i ^ 2) :=
      mul_le_mul_of_nonneg_left cs (div_nonneg hd hn.le)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem pickQuadratic (diag : ∀ i j, G i j = if i = j then d else 0)
    (hn : 0 < (Fintype.card ι : ℝ)) (hd : 0 ≤ d) (u : ι → ℝ) :
    (pick (Fintype.card ι) d - 1) * (∑ i, u i) ^ 2 ≤
      ∑ i, ∑ j, G i j * u i * u j :=
  quadratic diag hn hd (min_le_right ..) u

theorem quadraticIff (diag : ∀ i j, G i j = if i = j then d else 0)
    (hn : 0 < (Fintype.card ι : ℝ)) (hd : 0 ≤ d) :
    (∀ u : ι → ℝ, (a - 1) * (∑ i, u i) ^ 2 ≤ ∑ i, ∑ j, G i j * u i * u j) ↔
      a ≤ 1 + d / (Fintype.card ι : ℝ) := by
  constructor
  · intro h
    have one := h (fun _ => 1)
    rw [diagonal diag] at one
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq, ← mul_assoc] at one
    have l := (mul_le_mul_iff_left₀ hn).mp one
    linarith only [(le_div_iff₀ hn).mpr l]
  · exact fun h => quadratic diag hn hd h

theorem matrixRange (diag : ∀ i j, G i j = if i = j then d else 0)
    (hn : 2 ≤ (Fintype.card ι : ℝ)) (hd : 0 ≤ d) :
    (∃ a : ℝ, 0 < a ∧ a ≤ 2 ∧ d ≤ 2 + a ∧
      ∀ u : ι → ℝ, (a - 1) * (∑ i, u i) ^ 2 ≤ ∑ i, ∑ j, G i j * u i * u j) ↔
      d ≤ min 4 (3 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  have pn : 0 < (Fintype.card ι : ℝ) := by linarith
  simp only [quadraticIff diag pn hd]
  exact existsIff hn hd

end RotationVectorRange
