module
public import LeanSmallProblems.CHSH.CenteredIntervals

/-! # Five pair distances force a sharp order of loss in a four-row experiment -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

structure Band where
  l : ℝ
  r : ℝ
  ok : l ≤ r

namespace Band

def width (I : Band) := I.r - I.l

def mid (I : Band) := (I.l + I.r) / 2

def Pinned (I : Band) := (2 * I.mid) ^ 2 ≤ I.width

def gap (I J : Band) := max 0 (max (J.l - I.r) (I.l - J.r))

def pair (I J : Band) := I.gap J / 2

def fromRow {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J] (f : A → Column J)
    (h : ∀ i, (f i).Valid) (U : Finset J) : Band where
  l := profile f U
  r := -profile f Uᶜ
  ok := by
    have h0 := sum_nonneg (s := univ) (fun i _ => (h i).width_nonneg U)
    simp only [sum_sub_distrib, sum_neg_distrib] at h0
    unfold profile
    linarith

theorem fromRow_pinned {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (f : A → Column J) (h : ∀ i, (f i).Valid) (hn : ∑ i, (f i).mass = 1)
    (U : Finset J) : (fromRow f h U).Pinned := by
  simp only [Pinned, mid, width, fromRow]
  linear_combination normalized_pin h hn U

variable {I J K : Band}

theorem Pinned.singleton (h : I.Pinned) (hw : I.width = 0) :
    I.l = 0 ∧ I.r = 0 := by
  rw [Pinned, hw] at h
  have hm : I.mid = 0 := by nlinarith
  unfold mid at hm
  unfold width at hw
  constructor <;> linarith

theorem touching (I J : Band) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ t, I.l - x ≤ t ∧ t ≤ I.r + x ∧ J.l - y ≤ t ∧ t ≤ J.r + y) ↔
    I.gap J ≤ x + y := by
  have hi := I.ok
  have hj := J.ok
  rw [gap, max_le_iff, max_le_iff]
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  rintro ⟨_, h1, h2⟩
  exact ⟨max (I.l - x) (J.l - y), le_max_left _ _, max_le (by linarith) (by linarith),
    le_max_right _ _, max_le (by linarith) (by linarith)⟩

theorem pair_le (I J : Band) {t : ℝ} (ht : 0 ≤ t) :
    I.pair J ≤ t ↔
      ∃ v, I.l - t ≤ v ∧ v ≤ I.r + t ∧ J.l - t ≤ v ∧ v ≤ J.r + t := by
  rw [touching I J t t ht ht, pair]
  constructor <;> intro <;> linarith

theorem middle_width (hij : 0 < I.gap J) (hjk : 0 < J.gap K)
    (hi : I.gap J < I.gap K) (hk : J.gap K < I.gap K) :
    J.width = I.gap K - I.gap J - J.gap K := by
  have := I.ok
  have := J.ok
  have := K.ok
  unfold width gap at *
  grind

theorem gap_le_sq {r : ℝ} (hi : I.Pinned) (hj : J.Pinned)
    (hwi : I.width ≤ r) (hwj : J.width ≤ r) : I.gap J ^ 2 ≤ r := by
  have h1 := le_trans hi hwi
  have h2 := le_trans hj hwj
  have h3 : (I.mid - J.mid) ^ 2 ≤ r := by
    nlinarith only [h1, h2, sq_nonneg (I.mid + J.mid)]
  have h4 : I.gap J ≤ |I.mid - J.mid| := by
    have h := abs_nonneg (I.mid - J.mid)
    have h' := le_abs_self (I.mid - J.mid)
    have h'' := neg_le_abs (I.mid - J.mid)
    unfold gap mid at *
    exact max_le h (max_le (by linarith only [I.ok, J.ok, h''])
      (by linarith only [I.ok, J.ok, h']))
  have h5 := pow_le_pow_left₀ (show 0 ≤ I.gap J from le_max_left _ _) h4 2
  rw [sq_abs] at h5
  exact h5.trans h3

def Close (I J : Band) (s err dist : ℝ) := |I.pair J - s * dist| ≤ s * err

theorem small_middle {s err : ℝ} (hs : 0 < s) (he : err < 1 / 24)
    (hij : I.Close J s err (1 / 12)) (hjk : J.Close K s err (1 / 12))
    (hik : I.Close K s err (1 / 6)) : J.width ≤ 6 * s * err := by
  have ht := mul_lt_mul_of_pos_left he hs
  simp only [Close, pair, abs_le] at hij hjk hik
  rw [middle_width (I := I) (K := K) (by linarith) (by linarith) (by linarith) (by linarith)]
  linarith

/-- The long outer distance is not needed. Only the two inner bands need the
physical pin inequality. Distances are measured in worst-cell TV. -/
theorem five_distances {A B C D : Band} {s err : ℝ} (hs : 0 < s) (he : err < 1 / 24)
    (hb : B.Pinned) (hc : C.Pinned)
    (hab : A.Close B s err (1 / 12)) (hbc : B.Close C s err (1 / 12))
    (hcd : C.Close D s err (1 / 12)) (hac : A.Close C s err (1 / 6))
    (hbd : B.Close D s err (1 / 6)) :
    s * (1 / 6 - 2 * err) ^ 2 ≤ 6 * err := by
  have hg := gap_le_sq hb hc (small_middle hs he hab hbc hac) (small_middle hs he hbc hcd hbd)
  simp only [Close, pair, abs_le] at hbc
  have hl : s * (1 / 6 - 2 * err) ≤ B.gap C := by linarith
  have hp := mul_nonneg hs.le (show 0 ≤ 1 / 6 - 2 * err by linarith)
  have hh := (pow_le_pow_left₀ hp hl 2).trans hg
  apply le_of_mul_le_mul_left _ hs
  linear_combination hh

theorem four_impossible {A B C D : Band} {s : ℝ} (hs : 0 < s)
    (hb : B.Pinned) (hc : C.Pinned)
    (hab : A.pair B = s / 12) (hbc : B.pair C = s / 12) (hcd : C.pair D = s / 12)
    (hac : A.pair C = s / 6) (hbd : B.pair D = s / 6) : False := by
  have h := five_distances (A := A) (D := D) hs (err := 0) (by norm_num) hb hc
    (by rw [Close, hab]; ring_nf; simp) (by rw [Close, hbc]; ring_nf; simp)
    (by rw [Close, hcd]; ring_nf; simp) (by rw [Close, hac]; ring_nf; simp)
    (by rw [Close, hbd]; ring_nf; simp)
  linarith

end Band

end CHSH.Centered
