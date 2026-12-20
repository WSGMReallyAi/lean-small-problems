module

public import LeanSmallProblems.TopKVoting.Path

/-!
# Four-cycles at the two-omission cubic threshold

A two-edge path of sufficient coverage forces a bound on the reverse
diagonal. Using both diagonals forces growth around a square.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Square
open Paper Polar Linear TwoOmissions Cycles PolarLimit Paths

variable {k n : ℕ} {L r : ℝ} {σ : Profile k n} {a b c d : Fin n}

def threshold (L : ℝ) := 1 + L - L ^ 2

lemma price_lower (hl : 1 ≤ L) (σ : Profile k n) (a b : Fin n) :
    (1 + L) * h σ a b ≤ test σ L a b := by
  rw [h,← avg_mul]
  apply mono
  intro i
  unfold Paths.cmp price
  split_ifs <;> linarith

lemma reverse (hl : 1.2 ≤ L) (σ : Profile k n) (a b : Fin n) :
    2.2 ≤ test σ L a b + test σ L b a := by
  rw [test,test,← avg_add]
  apply le_trans (avg_const (σ := σ) 2.2).ge
  apply mono
  intro i
  unfold price
  split_ifs <;> linarith

lemma price_high (hl : 1.2 ≤ L) (σ : Profile k n) (a b : Fin n) :
    score σ a b ≤ test σ L a b := by
  apply mono
  intro i
  unfold duel price
  split_ifs <;> linarith

lemma third_sum (hk : n ≤ k + 2) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    1 ≤ h σ a b + h σ b c + h σ c a := by
  have base (u v z) : p σ u v z ≤ h σ u v := by
    apply mono
    intro i
    rw [top,Paths.cmp]
    split
    next he => rw [ite_eq_left he.1]
    next => split <;> norm_num
  linarith only [triple_sum (σ := σ) hk hab hbc hca,
    base a b c,base b c a,base c a b]

lemma triangle : h σ a c ≤ h σ a b + h σ b c := by
  rw [h,h,h,← avg_add]
  apply mono
  intro i
  have ht : Above (σ.report i) a c → Above (σ.report i) a b ∨ Above (σ.report i) b c := by
    simp only [← lt_rank]
    omega
  unfold Paths.cmp
  split_ifs <;> norm_num; tauto

lemma grow {x y : ℝ} (hl : 1.2 ≤ L) (hx : x < y) : step L x < step L y := by
  unfold step
  linarith [mul_lt_mul_of_pos_left hx (show 0 < L by linarith)]

variable [NeZero n]

lemma back (hl : 1.2 ≤ L) (e : Edge σ L a b) : 1 ≤ test σ L b a := by
  linarith [both (σ := σ) (w := a) (c := b),weak hl e,price_high hl σ b a]

/-- A two-edge path estimate. The third name need not have any outgoing edge. -/
lemma descent (hl : 1.2 ≤ L) (e : Edge σ L a b) (hbc : b ≠ c)
    (hac : a ≠ c) (ht : 1 ≤ test σ L a c) :
    h σ a b < step L (h σ b c) ∨
    cov σ a + (1 + L) * h σ a b < 2 - L + L * h σ b c := by
  by_cases hh : h σ a b < step L (h σ b c)
  · exact Or.inl hh
  have he := path_loss hl e hbc hac ht (not_lt.mp hh)
  have hv := mul_le_mul_of_nonneg_left (overlap_start (σ := σ) (w := a) (c := b) (d := c))
    (show 0 ≤ L by linarith)
  unfold step at he
  right
  linarith

/-- A weak reverse diagonal would bound all three cyclic comparison
shares by r, f(r) and f(f(r)), respectively. Their sum is exactly one. -/
theorem diagonal (hk : n ≤ k + 2) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (e : Edge σ L a b) (f : Edge σ L b c)
    (ha : threshold L ≤ cov σ a) (hb : 0.6 ≤ cov σ b) :
    1 ≤ test σ L c a := by
  have hl : 1.2 ≤ L := by linarith
  have hab := Cycles.ne hl e
  have hbc := Cycles.ne hl f
  have hac : a ≠ c := by rintro rfl; exact no_pair hl e f
  obtain ⟨hr0,hr1,hs,hf⟩ := parameters lo hi he hr
  by_contra! ht
  have hr' : h σ c a < r := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + L by linarith)
    linarith [price_lower (by linarith : 1 ≤ L) σ c a]
  have hg : h σ b c < step L r := by
    rcases descent hl f hac.symm hab.symm (back hl e) with h₁|h₁
    · exact h₁.trans (grow hl hr')
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + L by linarith)
    have hL := mul_lt_mul_of_pos_left hr' (show 0 < L by linarith)
    have ht' : 0.34 ≤ step L r := by linarith
    nlinarith
  have hu : h σ a b < L - 1 := by
    have htt : 1 ≤ test σ L a c := by linarith [reverse hl σ c a]
    rcases descent hl e hbc hac htt with h₁|h₁
    · exact (h₁.trans (grow hl hg)).trans_eq hf
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + L by linarith)
    have hL := mul_lt_mul_of_pos_left hg (show 0 < L by linarith)
    unfold threshold at ha
    unfold step at hf hL
    linarith
  linarith [third_sum (σ := σ) hk hab hbc hac.symm]

lemma rise (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (e : Edge σ L a b) (f : Edge σ L b c)
    (ha : threshold L ≤ cov σ a) (ht : 1 ≤ test σ L a c)
    (hu : 0.25 ≤ h σ a b) :
    h σ a b < h σ b c := by
  have hl : 1.2 ≤ L := by linarith
  have hac : a ≠ c := by rintro rfl; exact no_pair hl e f
  by_contra! hh
  rcases descent hl e (Cycles.ne hl f) hac ht with h₁|h₁
  · have h₂ : h σ b c ≤ 1 := by
      apply le_trans _ (avg_const (σ := σ) 1).le
      apply mono
      intro i
      unfold Paths.cmp; split <;> norm_num
    unfold step at h₁
    linarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ L by linarith)) (sub_nonneg.mpr h₂)]
  · unfold threshold at ha
    nlinarith

lemma floor (lo : 1.205 ≤ L) (hi : L ≤ 1.206) : 0.6 ≤ threshold L := by
  unfold threshold
  nlinarith

theorem no_square (hk : n ≤ k + 2) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2)
    (e : Edge σ L a b) (f : Edge σ L b c) (g : Edge σ L c d) (j : Edge σ L d a)
    (ha : threshold L ≤ cov σ a) (hb : threshold L ≤ cov σ b)
    (hc : threshold L ≤ cov σ c) (hd : threshold L ≤ cov σ d) : False := by
  have hr : (1 + L) * (1 / (1 + L)) = 1 := by
    have hL : 1 + L ≠ 0 := by linarith
    field_simp
  have h₀ := floor lo hi
  have h₁ := rise lo hi e f ha (diagonal hk lo hi he hr g j hc (h₀.trans hd))
  have h₂ := rise lo hi f g hb (diagonal hk lo hi he hr j e hd (h₀.trans ha))
  have h₃ := rise lo hi g j hc (diagonal hk lo hi he hr e f ha (h₀.trans hb))
  have h₄ := rise lo hi j e hd (diagonal hk lo hi he hr f g hb (h₀.trans hc))
  have hl : 1.2 ≤ L := by linarith
  have hac : c ≠ a := by rintro rfl; exact no_pair hl e f
  have hs := third_sum (σ := σ) hk (Cycles.ne hl e) (Cycles.ne hl f) hac
  have ht := triangle (σ := σ) (a := c) (b := d) (c := a)
  have hn : h σ a b < 0.25 := by
    by_contra! hh
    have x := h₁ hh
    have y := h₂ (hh.trans x.le)
    have z := h₃ (hh.trans (x.trans y).le)
    linarith [h₄ (hh.trans ((x.trans y).trans z).le)]
  have hd' : h σ d a < 0.25 := by by_contra! h; linarith [h₄ h]
  have hc' : h σ c d < 0.25 := by by_contra! h; linarith [h₃ h]
  have hb' : h σ b c < 0.25 := by by_contra! h; linarith [h₂ h]
  linarith

end TopKVoting.Square
