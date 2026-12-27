module
public import LeanSmallProblems.CHSH.GapRows

/-! # Exact marginal-preserving movement of the hidden interval endpoint -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

variable {A : Type*} [Fintype A]

theorem adjust {m r s v w b : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrm : r ≤ m) (hsm : s ≤ m)
    (hv : 0 ≤ v ∧ v ≤ max 0 (r + s - m))
    (hw : 0 ≤ w ∧ w ≤ max 0 (m - (r + s)))
    (hb : 0 ≤ b) (h1 : b ≤ 1) :
    0 ≤ r - b * (v - w) ∧ r - b * (v - w) ≤ m := by
  have hv' : v ≤ r := by grind
  have hw' : w ≤ m - r := by grind
  have hu := mul_le_of_le_one_left hv.1 h1
  have ht := mul_le_of_le_one_left hw.1 h1
  constructor <;> nlinarith only [hu,ht,hv',hw',mul_nonneg hb hw.1,mul_nonneg hb hv.1]

theorem moved {m r s v w b : ℝ}
    (hv : 0 ≤ v ∧ v ≤ max 0 (r + s - m))
    (hw : 0 ≤ w ∧ w ≤ max 0 (m - (r + s))) :
    max 0 ((r - b * (v - w)) + (s - (1-b) * (v-w)) - m) = max 0 (r+s-m) - v := by
  rw [show (r - b * (v - w)) + (s - (1-b) * (v-w)) - m = r+s-m-v+w by ring]
  grind

theorem half_cell (m r v : A → ℝ) :
    tv (cell m r) (cell m v) = ∑ a, |r a - v a| := by
  rw [tv, div_eq_iff (two_ne_zero), sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [Fintype.sum_bool, cell, ite_true, Bool.false_eq_true, ite_false]
  rw [show m a - r a - (m a - v a) = -(r a - v a) by ring, abs_neg]
  ring

theorem move_tv {d b : ℝ} (m r v w : A → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a)
    (sv : ∑ a, v a = d) (sw : ∑ a, w a = d) (hb : 0 ≤ b) :
    tv (cell m r) (cell m (fun a => r a - b * (v a - w a))) ≤ b * (2 * d) := by
  rw [half_cell]
  calc
    _ ≤ ∑ a, b * (v a + w a) := by
      apply sum_le_sum
      intro a _
      rw [sub_sub_cancel, abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left
        (by rw [abs_le]; constructor <;> linarith [hv a,hw a]) hb
    _ = _ := by rw [← mul_sum, sum_add_distrib, sv, sw]; ring

theorem portion {d b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : 2 * d ≤ b + c) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ β * (2 * d) ≤ b ∧ (1-β) * (2 * d) ≤ c := by
  rcases (add_nonneg hb hc).eq_or_lt with hz | hp
  · exact ⟨0,le_rfl,zero_le_one,by linarith,by linarith⟩
  refine ⟨b/(b + c), div_nonneg hb hp.le, (div_le_one hp).mpr (by linarith), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left h hb
  rw [show 1-b/(b + c) = c/(b + c) by field_simp; ring, div_mul_eq_mul_div,
    div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left h hc

namespace Row
variable (P : Row A)

def Close (Q : Row A) (b c : ℝ) := tv P.left Q.left ≤ b ∧ tv P.right Q.right ≤ c

def Fixed (Q : Row A) := P.m = Q.m ∧ P.R = Q.R ∧ P.S = Q.S

theorem lower_move {t b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : P.Bounds t)
    (hl : t ≤ P.low) (h : 2 * (P.low - t) ≤ b + c) :
    ∃ Q : Row A, P.Fixed Q ∧ P.Close Q b c ∧ Q.Fits t := by
  let d := P.low - t
  have hd : 0 ≤ d := sub_nonneg.mpr hl
  let e := fun a => max 0 (P.r a + P.s a - P.m a)
  let f := fun a => max 0 (P.m a - (P.r a + P.s a))
  have hf : ∑ a, f a = P.low - (P.R + P.S - 1) := by
    rw [low, R, S, ← P.total, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold f
    grind
  obtain ⟨v,sv,hv⟩ := submass e (fun _ => le_max_left _ _) hd
    (show d ≤ P.low from sub_le_self _ ht.1)
  obtain ⟨w,sw,hw⟩ := submass f (fun _ => le_max_left _ _) hd
    (by rw [hf]; exact sub_le_sub (le_refl _) ht.2.1)
  obtain ⟨β,h0,h1,hb',hc'⟩ := portion hb hc h
  have h0' : 0 ≤ 1-β := sub_nonneg.mpr h1
  have hr a := adjust (P.r0 a) (P.s0 a) (P.r1 a) (P.s1 a) (hv a) (hw a) h0 h1
  have hs a := adjust (P.s0 a) (P.r0 a) (P.s1 a) (P.r1 a)
    (v := v a) (w := w a) (by rw [add_comm (P.s a)]; exact hv a)
    (by rw [add_comm (P.s a)]; exact hw a) h0' (sub_le_self _ h0)
  let Q : Row A :=
    ⟨P.m, fun a => P.r a - β * (v a - w a), fun a => P.s a - (1-β) * (v a - w a),
      P.total, fun a => (hr a).1, fun a => (hs a).1, fun a => (hr a).2, fun a => (hs a).2⟩
  have mv (g : A → ℝ) (z : ℝ) : ∑ a, g a = ∑ a, (g a - z * (v a - w a)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sv, sw, sub_self, mul_zero, sub_zero]
  refine ⟨Q, ⟨rfl, mv _ _, mv _ _⟩, ⟨?_,?_⟩, ?_⟩
  · exact (move_tv _ _ v w (fun a => (hv a).1) (fun a => (hw a).1) sv sw h0).trans hb'
  · exact (move_tv _ _ v w (fun a => (hv a).1) (fun a => (hw a).1) sv sw h0').trans hc'
  have he : Q.low = t := by
    calc
      _ = ∑ a, (e a - v a) := sum_congr rfl fun a _ => moved (hv a) (hw a)
      _ = _ := by rw [sum_sub_distrib, sv]; exact sub_sub_cancel _ _
  exact (Q.fits_iff _).mpr ⟨he.le,he.ge.trans Q.low_le_high⟩

end Row

end CHSH.Gap
