module

public import LeanSmallProblems.TopKVoting.LongCycle

/-!
# Passing to a subset of candidate names

The inequalities in Rows describe the relaxed ballot score in Projection.py.
This module proves necessity of those inequalities before vertex enumeration.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Projection
open Paper Polar Linear TwoOmissions Biased Cycles PolarLimit Paths LongCycle

variable {k n : ℕ} {L r : ℝ} {σ : Profile k n} {w c d : Fin n}

open Classical in
def clipped (x : Fin n → ℝ) (M : ℝ) (w a : Fin n) :=
  if a = w then x w else min M (x a)

/-- Only inequalities concerning retained names need to be kept. -/
structure Rows (σ : Profile k n) (S : Finset (Fin n)) (w : Fin n)
    (y : Fin n → ℝ) (M : ℝ) (D z : σ.voters → ℝ) : Prop where
  base : ∀ i, 0 ≤ D i
  drop : ∀ i a b, a ∈ S → b ∈ S → Above (σ.report i) a b → y a - y b ≤ D i
  miss : ∀ i b, b ∈ S → b ∉ listed σ.report i → M - y b ≤ D i
  gap : ∀ i, w ∈ listed σ.report i → y w - M ≤ D i
  cap : ∀ i, w ∈ listed σ.report i → z i ≤ M
  after : ∀ i b, b ∈ S → Above (σ.report i) w b → z i ≤ y b
  self : ∀ i, z i ≤ y w

variable [NeZero n]

lemma rows (v : Witness σ L w c) (S : Finset (Fin n)) :
    Rows σ S w (clipped v.x v.M w) v.M (fun i => inversion (σ.report i) v.x)
      (fun i => suffix (σ.report i) v.x w) := by
  have nn (i) : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
  have gap (i) (hi : w ∈ listed σ.report i) :
      v.x w - v.M ≤ inversion (σ.report i) v.x :=
    (sub_le_sub_left (v.cap i hi) _).trans (suffix_gap _)
  have upper (a) : clipped v.x v.M w a ≤ v.x a := by
    unfold clipped
    split <;> simp_all only [le_refl, min_le_iff, or_true]
  refine ⟨nn,?_,?_,?_,v.cap,?_,?_⟩
  · intro i a b _ _ h
    have hab := inversion_ge (x := v.x) h
    have ua := upper a
    unfold clipped at *
    by_cases hb : b = w
    · rw [ite_eq_left hb]
      rw [hb] at hab
      linarith
    rw [ite_eq_right hb]
    rcases min_choice v.M (v.x b) with he|he
    · rw [he]
      split
      next ha =>
        subst a
        exact gap i (above_mem h)
      next => linarith [min_le_left v.M (v.x a),nn i]
    · rw [he]
      linarith
  · intro i b _ hb
    have h := v.pay i b hb
    unfold clipped
    split
    · subst b
      exact h
    · rcases min_choice v.M (v.x b) with he|he <;> rw [he] <;> linarith [nn i]
  · simpa [clipped] using gap
  · intro i b _ hb
    have h := suffix_le (x := v.x) (Or.inr hb)
    unfold clipped
    split
    · subst b
      exact h
    · exact le_min (v.cap i (above_mem hb)) h
  · intro i
    simp only [clipped,ite_true]
    exact suffix_le (Or.inl rfl)


/-- Any edge gives one common choice of clipped radii on any retained set. -/
theorem project (hl : 1.2 ≤ L) (e : Edge σ L w c) (S : Finset (Fin n)) :
    ∃ (y : Fin n → ℝ) (M : ℝ) (D z : σ.voters → ℝ),
      (∀ a, 0 ≤ y a) ∧ y c = 0 ∧ 0 ≤ M ∧ M ≤ y w ∧
      (∀ a, a ≠ w → y a ≤ M) ∧ Rows σ S w y M D z ∧ L * share σ D < share σ z := by
  obtain ⟨v⟩ := witness hl e
  refine ⟨clipped v.x v.M w,v.M,_,_,?_,?_,v.nonneg,by simpa [clipped] using v.le,?_,
    rows v S,?_⟩
  · intro a
    unfold clipped
    split
    · exact v.pos w
    · exact le_min v.nonneg (v.pos a)
  · simp [clipped,(Cycles.ne hl e).symm,v.zero,min_eq_right v.nonneg]
  · intro a ha
    simp [clipped,ha]
  · have h := v.loss
    rw [avg_add,avg_sub,avg_const,avg_mul] at h
    linarith

/-- In the second projected edge, a template with d at radius zero forces
a shortcut. X is the radius of w and M is normalized to one. -/
lemma shortcut (hl : 1.2 ≤ L) (hr : (1 + L) * r = 1) (e : Edge σ L w c)
    (u : Link σ L r c d) {X : ℝ} (hx : 1 ≤ X)
    (hv : L * ((X - 1) * cov σ w + 1 - cov σ d) <
      (X - 1) * (1 - cov σ w) + 1 - h σ w d) : Link σ L r w d := by
  refine ⟨source hl hr e,u.2.1,?_⟩
  unfold step
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr e.1)]

/-- Template 10 would require h_wc < f(p) with p the projected first
share of c. This is impossible even with p relaxed to h_cd. -/
lemma no_ten (hk : k + 2 = n) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (e : Edge σ L w c) (u : Link σ L r c d) :
    step L (h σ c d) ≤ h σ w c := by
  have hl : 1.2 ≤ L := by linarith
  have hcd : c ≠ d := by rintro rfl; exact u.2.1.not_ge u.1
  have hwd : w ≠ d := by rintro rfl; exact u.2.1.not_ge (source hl hr e)
  have hs := step_lt (by linarith : 1 ≤ L) (u.2.2.le.trans (step_lt (by linarith) u.2.1.le))
  rw [(parameters lo hi he hr).2.2.2] at hs
  exact hs.trans (((terminal hl hr u.2.1).trans (link_heavy u)).le.trans
    (third hk (Cycles.ne hl e) hwd hcd))

end TopKVoting.Projection
