module

public import LeanSmallProblems.TopKVoting.Jump

/-! # The exact factorial limit at a fixed omission fraction -/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace TopKVoting.Scale
open Paper

variable {k n : ℕ} [NeZero n]

lemma one_le (h : k ≤ n) : 1 ≤ Paper.W k n := by
  rw [Paper.minimax]
  let σ : Profile k n := { voters := Unit, report := fun _ => Fin.castLEEmb h }
  apply le_iSup_of_le σ
  apply le_iInf
  intro a
  unfold distortion
  apply le_iSup_of_le ℝ
  apply le_iSup_of_le (inferInstance : PseudoMetricSpace ℝ)
  apply le_iSup_of_le (fun _ => 0)
  apply le_iSup_of_le (fun _ => 0)
  apply le_iSup_of_le (show Consistent σ.report (fun _ => (0 : ℝ)) (fun _ => 0) from
    fun _ _ _ _ => le_rfl)
  simp [ratio,best,avg,cost]

lemma pure_le {r : ℕ} [NeZero r] (hkn : k ≤ n) :
    Paper.W k n ≤ Paper.W (k * r) (n * r) := by
  by_cases ht : Paper.W (k * r) (n * r) = ⊤
  · simp [ht]
  have hd : 1 ≤ (Paper.W (k * r) (n * r)).toReal := by
    simpa using ENNReal.toReal_mono ht (one_le (Nat.mul_le_mul_right r hkn))
  apply le_trans _ (ENNReal.ofReal_toReal ht).le
  apply (Paper.guarantee_iff hd).mp
  apply Clones.pure (le_refl (k * r))
  exact (Paper.guarantee_iff hd).mpr (ENNReal.ofReal_toReal ht).ge

def value (random : Bool) (k n : ℕ) [NeZero n] : ℝ≥0∞ :=
  if random then ENNReal.ofReal (Mixed.optimal k n) else Paper.W k n

def multiple (random : Bool) (k n r : ℕ) [NeZero n] : ℝ≥0∞ :=
  if h : r = 0 then 0 else
    let _ : NeZero r := ⟨h⟩
    value random (k * r) (n * r)

def envelope (random : Bool) (k n : ℕ) [NeZero n] := ⨆ r, multiple random k n r

lemma divides (random : Bool) (hk : 1 ≤ k) (hkn : k ≤ n)
    {r s : ℕ} (hs : s ≠ 0) (h : r ∣ s) :
    multiple random k n r ≤ multiple random k n s := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨hr,hu⟩ := mul_ne_zero_iff.mp hs
  have : NeZero r := ⟨hr⟩
  have : NeZero u := ⟨hu⟩
  unfold multiple
  rw [dite_eq_right hr,dite_eq_right hs]
  have he : value random (k * r) (n * r) ≤
      value random (k * r * u) (n * r * u) := by
    cases random
    · exact pure_le (Nat.mul_le_mul_right r hkn)
    · apply ENNReal.ofReal_le_ofReal
      exact Clones.optimal_le (Nat.mul_pos hk (Nat.pos_of_ne_zero hr))
        (Nat.mul_le_mul_right r hkn)
        (Nat.mul_pos (Nat.mul_pos hk (Nat.pos_of_ne_zero hr)) (Nat.pos_of_ne_zero hu)) le_rfl
  simpa only [Nat.mul_assoc] using he

theorem factorial_limit (random : Bool) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Tendsto (fun j => multiple random k n (Nat.factorial j)) atTop
      (𝓝 (envelope random k n)) := by
  have hm : Monotone (fun j => multiple random k n (Nat.factorial j)) :=
    fun _ _ h => divides random hk hkn (Nat.factorial_pos _).ne' (Nat.factorial_dvd_factorial h)
  have eq : envelope random k n = ⨆ j, multiple random k n (Nat.factorial j) := by
    apply le_antisymm
    · apply iSup_le
      intro r
      by_cases hr : r = 0
      · simp [multiple,hr]
      exact le_iSup_of_le r (divides random hk hkn (Nat.factorial_pos r).ne'
        (Nat.dvd_factorial (Nat.pos_of_ne_zero hr) le_rfl))
    exact iSup_le fun j => le_iSup (fun r => multiple random k n r) (Nat.factorial j)
  rw [eq]
  exact tendsto_atTop_iSup hm

theorem positive_fraction (hk : 1 ≤ k) (hkn : k < n) :
    ENNReal.ofReal (1 + 2 / Real.sqrt 3) ≤ envelope true k n := by
  apply le_iSup_of_le 2
  unfold multiple
  rw [dite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  exact ENNReal.ofReal_le_ofReal (Jump.lower (by omega) (by omega))

theorem gap (hk : 1 ≤ k) (hkn : k < n)
    (full : envelope true n n ≤ ENNReal.ofReal 2.1248) :
    envelope true n n < envelope true k n := by
  apply lt_of_le_of_lt full
  apply lt_of_lt_of_le _ (positive_fraction hk hkn)
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]

end TopKVoting.Scale
