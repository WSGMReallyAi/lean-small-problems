module
public import LeanSmallProblems.CHSH.GapMove

/-! # Cellwise TV bounds are equivalent to enlarging each hidden interval -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

variable {A : Type*} [Fintype A]

namespace Row
variable (P Q : Row A)

theorem flip_tv : tv P.flip.right Q.flip.right = tv P.right Q.right := by
  simp only [tv, Fintype.sum_bool, right, cell, flip, sub_sub_cancel, ite_true, ite_false,
    Bool.false_eq_true]
  simp_rw [add_comm |P.m _ - P.s _ - (_ - _)|]

theorem restore {t b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : P.Bounds t)
    (hl : 2 * (P.low - t) ≤ b + c) (hh : 2 * (t - P.high) ≤ b + c) :
    ∃ Q : Row A, P.Fixed Q ∧ P.Close Q b c ∧ Q.Fits t := by
  rcases le_total t P.low with hs | hs
  · exact P.lower_move hb hc ht hs hl
  rcases le_total t P.high with hn | hn
  · refine ⟨P, ⟨rfl,rfl,rfl⟩, ?_, (P.fits_iff _).mpr ⟨hs,hn⟩⟩
    simpa [Close,tv] using And.intro hb hc
  have hf : P.flip.Bounds (P.R - t) := by
    obtain ⟨h1,h2,h3,h4⟩ := ht
    rw [Bounds, flip_s, show P.flip.R = P.R from rfl]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨U,⟨hm,hr,hs⟩,⟨ht1,ht2⟩,hu⟩ := P.flip.lower_move hb hc hf
    (by rw [flip_low]; linarith) (by rw [flip_low]; linarith)
  change P.R = U.R at hr
  rw [flip_s] at hs
  refine ⟨U.flip, ⟨hm,hr,?_⟩, ⟨ht1,?_⟩, (U.flip.fits_iff _).mpr ?_⟩
  · rw [flip_s]; linarith
  · rw [← flip_tv, flip_flip]
    exact ht2
  obtain ⟨ha,hb⟩ := (U.fits_iff _).mp hu
  rw [U.flip_low, U.flip_high]
  exact ⟨by linarith,by linarith⟩

theorem flip_q : P.flip.p = P.q := by
  unfold p q
  apply sum_congr rfl
  intro a _
  simp only [flip]
  congr 1
  ring

theorem variation_one (a : A) :
    2 * (|P.r a + P.s a - P.m a| - |Q.r a + Q.s a - Q.m a|) ≤
    (∑ b, |P.left a b - Q.left a b|) + (∑ b, |P.right a b - Q.right a b|) := by
  simp only [left, right, cell, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  have hh (x y z t u v : ℝ) (he : 2 * (x - y) = z - t + (u - v)) :
      2 * (|x| - |y|) ≤ |z| + |t| + (|u| + |v|) := by
    have h := abs_sub_abs_le_abs_sub x y
    have hd := (abs_add_le (z-t) (u-v)).trans
      (add_le_add (abs_sub _ _) (abs_sub _ _))
    rw [← he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans hd
  exact hh _ _ _ _ _ _ (by ring)

theorem p_bound {b c : ℝ} (h : P.Close Q b c) : P.p ≤ Q.p + (b + c) := by
  have ht := sum_le_sum (s := univ) (fun a _ => P.variation_one Q a)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib] at ht
  obtain ⟨h1,h2⟩ := h
  simp only [tv] at h1 h2
  unfold p
  linarith

theorem q_bound {b c : ℝ} (h : P.Close Q b c) : P.q ≤ Q.q + (b + c) := by
  rw [← flip_q, ← Q.flip_q]
  exact p_bound _ _ ⟨h.1, by rw [flip_tv]; exact h.2⟩

end Row

end CHSH.Gap
