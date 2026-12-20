module

public import LeanSmallProblems.TopKVoting.Restore

/-! # Two distinct sources of protection at 11/3 -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Fold
open Paper Polar Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut RingCut

variable {k n : ℕ} {σ : Profile k n} {S : Finset (Fin n)} {g : Fin n → Fin n}
  {a w c : Fin n} {B : ℝ}

/-- No restriction on the size of the electorate or the number of omitted names.
Only a pointwise half-rate, zero exceptional mass and the mean B are needed. -/
lemma mean_test {t h X A U D Z : ℝ} (ht : 1 / 2 ≤ t) (hm : 2 * B ≤ 1 - t)
    (hx : 0 ≤ X) (ha : 0 ≤ A) (hax : A ≤ X)
    (hf : 4 / 3 * D < Z) (hg : X + U ≤ D + Z) (gross : Z - D ≤ B * X)
    (net : Z - D ≤ B * A + 0.5 * U)
    (hz : A * t + (X - A) * h ≤ X - Z) (hs : 1 - t - h ≤ B)
    (cap : Z ≤ (1 - t) * A + t * (X - A) + 1.5 * U) : 3 / 13 < B := by
  by_contra! hb
  have bl := mul_le_mul_of_nonneg_right hb hx
  have ba := mul_le_mul_of_nonneg_right hb ha
  rcases le_total X (2 * A) with hbig|hsmall
  · have hy : (1 - B) * X ≤ 2 * (X - Z) := by
      have bn : 0 ≤ B * (2 * A - X) := by
        by_cases e : B < 0
        · exfalso
          linarith only [hf,hg,gross,net,mul_nonpos_of_nonpos_of_nonneg e.le hx,
            mul_nonpos_of_nonpos_of_nonneg e.le ha,hx]
        exact mul_nonneg (not_lt.mp e) (by linarith)
      linarith only [hz,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hax),bn,
        mul_nonneg (show 0 ≤ 2*t-1 by linarith) (sub_nonneg.mpr hbig)]
    linarith only [cap,hy,bl,hg,hf,
      mul_nonneg (show 0 ≤ 2*t-1 by linarith) (sub_nonneg.mpr hbig)]
  by_cases hh : 1 / 5 ≤ h
  · linarith only [hz,mul_le_mul_of_nonneg_right hs ha,ba,net,hf,hg,
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hsmall)]
  have lo : B ≤ h := by linarith only [hm,hs]
  have tt : 0.4 ≤ t - h := by linarith only [lo,hs,not_le.mp hh]
  linarith only [gross,net,hg,hf,hz,mul_le_mul_of_nonneg_right tt ha,
    mul_le_mul_of_nonneg_right lo hx,mul_le_mul_of_nonneg_right
      (show B ≤ 0.2 by linarith only [lo,not_le.mp hh]) ha]

variable [NeZero n]

theorem mean_required (ht : 1 / 2 ≤ cov σ w) (hm : 2 * B ≤ 1 - cov σ w)
    (tk : Pack.Ticket σ S w 0.5 B 0) (hc : c ∈ S) (e : Edge σ (4 / 3) w c) :
    3 / 13 < B := by
  obtain ⟨v⟩ := witness (by norm_num) e
  obtain ⟨hx,ha,hax,hf,hg,hb,he,hz,hs⟩ :=
    Pack.account_for tk hc (Cycles.ne (by norm_num) e) v
  have hh := Pack.capped tk hc v
  dsimp only at hh
  apply mean_test ht hm hx ha hax hf hg hb (by simpa using he) hz hs
  rw [sub_sub_cancel]
  linarith only [hh]

/-- At a crossing, the two joint-omission events share the reference but
are disjoint. For the path-loss branch we can pay from both partners. -/
theorem two_sources (hk : k + 2 = n) (hu : Core σ (4 / 3) S g) (ha : a ∈ S)
    (cross : Cross σ (4 / 3) g w a)
    (hs : step (4 / 3) (h σ (g a) w) ≤ h σ a (g a)) :
    1 / 6 - 49 / 12 * (cov σ w - 1 / 2) < pair σ a w ∧
    1 / 3 - 77 / 12 * (cov σ w - 1 / 2) < pair σ a w + pair σ (g a) w := by
  have e := (hu.2.1 a ha).2
  obtain ⟨hq,hp,_⟩ := expense hk (by norm_num) e cross
  obtain ⟨haw,hbw,hwa,hwb⟩ := cross
  have ht : 1 ≤ test σ (4 / 3) a w := le_of_not_gt fun h =>
    hwa.not_gt (AllSizes.weak_bound (by norm_num) h)
  have hf := path_loss (by norm_num) e hbw haw ht hs
  have ho := Link.disjoint (σ := σ) (a := a) (b := g a) (c := w)
  have hl := floor_half hk hu ha
  have hj := Bridge.joint (σ := σ) haw
  unfold step at hf hwb
  constructor <;> linarith only [hf,ho,hl,hj,hq,hp,hwb]

theorem near (hk : k + 2 = n) (hu : Core σ (4 / 3) S g) (ha : a ∈ S)
    (cross : Cross σ (4 / 3) g w a) (ht : cov σ w ≤ 19 / 37) :
    1 / 3 - 77 / 12 * (cov σ w - 1 / 2) < pair σ a w + pair σ (g a) w := by
  apply (two_sources hk hu ha cross ?_).2
  obtain ⟨hq,hp,_⟩ := expense hk (by norm_num) (hu.2.1 a ha).2 cross
  have hb := cross.2.2.2
  unfold step at *
  linarith only [hq,hp,hb,ht]

/-- Necessary on the same profile, for the same ticket winner. The last
inequality says that even a 6/65 discount on both pairs would be enough. -/
theorem obstruction (hk : k + 2 = n) (hu : Core σ (4 / 3) S g) (hw : w ∈ S)
    (hm : 2 * B ≤ 1 - cov σ w) (tk : Pack.Ticket σ S w 0.5 B 0) :
    3 / 13 < B ∧ cov σ w < 7 / 13 ∧
    ∃ a ∈ S, Cross σ (4 / 3) g w a ∧ h σ a (g a) < 7 / 39 ∧
      (1 - cov σ w) / 2 - 6 / 65 * (pair σ a w + pair σ (g a) w) < 3 / 13 ∧
      (cov σ w ≤ 19 / 37 →
        (1 - cov σ w) / 2 - 3 / 52 * (pair σ a w + pair σ (g a) w) < 3 / 13) := by
  have low := floor_half hk hu hw
  obtain ⟨hd,ed⟩ := hu.2.1 w hw
  have hb := mean_required low.le hm tk hd ed
  have high : cov σ w < 7 / 13 := by linarith
  have sw := Pack.support tk hd (Cycles.ne (by norm_num) ed)
  have start : step (4 / 3) (cov σ w) ≤ h σ (g w) w := by
    unfold step
    linarith only [score_lower σ w (g w),AllSizes.weak_edge (by norm_num) ed,sw,high,hm]
  obtain ⟨a,ha,hx⟩ := start_cross (by norm_num) hu hw start
  obtain ⟨hq,_,he⟩ := expense hk (by norm_num) (hu.2.1 a ha).2 hx
  refine ⟨hb,high,a,ha,hx,?_,?_,?_⟩
  · unfold step at he
    rcases he with he|he <;> linarith only [he,high,floor_half hk hu ha]
  · rcases le_total (cov σ w) (19 / 37) with h|h
    · linarith only [near hk hu ha hx h,low,h]
    linarith only [hq,h,pair_pos σ a w]
  · intro h
    linarith only [near hk hu ha hx h,low]

end TopKVoting.Fold
