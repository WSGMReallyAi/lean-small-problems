module

public import LeanSmallProblems.CHSH.SharedSwitch

/-! # Exact uniform vector distance for the symmetric phase table -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Plane

def Near (T U : Table) (d : ℝ) := ∀ i j, ‖T i j - U i j‖ ≤ d

def radius (s : ℝ) := (1 + s - √(1 + 2*s - s^2)) / 2

lemma radius_spec {s : ℝ} (hs : 0 ≤ s) (hi : s ≤ 1) :
    0 ≤ radius s ∧ radius s ≤ s ∧ (1-radius s)^2 + (s-radius s)^2 = 1 := by
  have b : 0 ≤ 1 + 2*s - s^2 := by nlinarith
  have h := Real.sq_sqrt b
  have p := Real.sqrt_nonneg (1 + 2*s - s^2)
  unfold radius
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma probe_close {c s d : ℝ} {Q : Table} (h : Near (shape c s 1) Q d) :
    1 - d ≤ (probe Q).re ∧ s - d ≤ (probe Q).im := by
  have a := le_trans (Complex.abs_re_le_norm _) (h true false)
  have b := le_trans (Complex.abs_re_le_norm _) (h false true)
  have u := le_trans (Complex.abs_im_le_norm _) (h true true)
  have v := le_trans (Complex.abs_im_le_norm _) (h false false)
  simp [shape, abs_le] at a b u v
  simp only [probe]
  constructor <;> linarith

theorem switch_distance {c s : ℝ} (hs : 0 ≤ s) (unit : c ^ 2 + s ^ 2 = 1) :
    IsLeast {d : ℝ | ∃ Q ∈ Switch, Near (shape c s 1) Q d} (radius s) := by
  have hi : s ≤ 1 := by nlinarith [sq_nonneg c]
  obtain ⟨h0,h1,h2⟩ := radius_spec hs hi
  have hx : |c| ≤ 1 - radius s := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_abs]
    nlinarith
  constructor
  · refine ⟨shape c (s-radius s) (1-radius s), (shape_iff hx).mpr h2.le, fun i j => ?_⟩
    rw [norm_iff h0]
    simp only [shape]
    split_ifs <;> simp only [Complex.sub_re, Complex.sub_im] <;> linarith
  · rintro d ⟨Q,hQ,hd⟩
    obtain ⟨a,b⟩ := probe_close hd
    have g := (norm_iff zero_le_one).mp (probe_bound hQ)
    by_contra! h
    have u : (1-radius s)^2 < (probe Q).re^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have v : (s-radius s)^2 < (probe Q).im^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    linarith

theorem switch_visibility {c s t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t) :
    shape (t*c) (t*s) t ∈ Switch ↔ t ^ 2 * (1 + s ^ 2) ≤ 1 := by
  have hx : |t*c| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hc
  rw [shape_iff hx]
  ring_nf

end CHSH.Quantum.Shared.Plane
