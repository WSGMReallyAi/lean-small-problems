module

public import LeanSmallProblems.TopKVoting.Cycles

/-!
# Paths terminating at a candidate of low coverage

The loss splits at the radius of the terminal name. Only ballots
listing all three names in reverse path order can incur overlap.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Paths
open Paper Polar Linear TwoOmissions Biased Cycles PolarLimit

variable {k n : ℕ} {L r : ℝ} {σ : Profile k n} {w c d : Fin n}

open Classical in
def cmp (σ : Profile k n) (a b : Fin n) (i : σ.voters) : ℝ :=
  if Above (σ.report i) a b then 1 else 0

def h (σ : Profile k n) (a b : Fin n) := share σ (cmp σ a b)

open Classical in
def rev (σ : Profile k n) (w c d : Fin n) (i : σ.voters) : ℝ :=
  if w ∈ listed σ.report i ∧ Above (σ.report i) c w ∧ Above (σ.report i) d c
  then 1 else 0

def overlap (σ : Profile k n) (w c d : Fin n) := share σ (rev σ w c d)

lemma cmp_eq (hw : w ≠ c) : h σ w c = lossAt σ {c} w := by
  classical
  unfold h lossAt
  congr 1
  funext i
  simp [cmp,gain,hw]
  split <;> norm_num

lemma cover_pos (σ : Profile k n) (a : Fin n) : 0 ≤ cov σ a := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  unfold hit; split <;> norm_num

lemma overlap_end : overlap σ w c d ≤ cov σ d := by
  apply mono
  intro i
  rw [rev]
  split
  next he => rw [hit,ite_eq_left (above_mem he.2.2)]
  next => unfold hit; split <;> norm_num

lemma overlap_start : overlap σ w c d + h σ w c ≤ cov σ w := by
  rw [overlap,h,← avg_add]
  apply mono
  intro i
  rw [rev,cmp]
  split
  next he =>
    have hn : ¬ Above (σ.report i) w c := fun hh =>
      ((lt_rank i).mpr hh).not_ge ((lt_rank i).mpr he.2.1).le
    rw [ite_eq_right hn,hit,ite_eq_left he.1,add_zero]
  next =>
    split
    next he => rw [hit,ite_eq_left (above_mem he),zero_add]
    next => unfold hit; split <;> norm_num

lemma overlap_mid : overlap σ w c d + h σ c d ≤ cov σ c := by
  rw [overlap,h,← avg_add]
  apply mono
  intro i
  rw [rev,cmp]
  split
  next he =>
    have hn : ¬ Above (σ.report i) c d := fun hh =>
      ((lt_rank i).mpr hh).not_ge ((lt_rank i).mpr he.2.2).le
    rw [ite_eq_right hn,hit,ite_eq_left (above_mem he.2.1),add_zero]
  next =>
    split
    next he => rw [hit,ite_eq_left (above_mem he),zero_add]
    next => unfold hit; split <;> norm_num

open Classical in
def price (σ : Profile k n) (L : ℝ) (w d : Fin n) (i : σ.voters) : ℝ :=
  if Above (σ.report i) w d then 1 + L else if Above (σ.report i) d w then 0 else L


def test (σ : Profile k n) (L : ℝ) (w d : Fin n) := share σ (price σ L w d)


lemma test_low (hl : 1 ≤ L) (hb : pair σ w d ≤ L - (1 + L) * cov σ d) :
    1 ≤ test σ L w d := by
  have hh : (1 + L) * (1 - cov σ d) - pair σ w d ≤ test σ L w d := by
    change (1 + L) * (1 - share σ (hit (listed σ.report) d)) -
      share σ (fun i => (1 - hit (listed σ.report) w i) * (1 - hit (listed σ.report) d i)) ≤ _
    have eq : 1 - share σ (hit (listed σ.report) d) =
        share σ (fun i => 1 - hit (listed σ.report) d i) := by rw [avg_sub,avg_const]
    rw [eq,← avg_mul,← avg_sub]
    apply mono
    intro i
    by_cases hd : d ∈ listed σ.report i
    · rw [hit,ite_eq_left hd,price]
      split_ifs <;> linarith
    have hn : ¬ Above (σ.report i) d w := fun he => hd (above_mem he)
    by_cases hw : w ∈ listed σ.report i
    · obtain ⟨j,_,hj⟩ := mem_map.mp hw
      have he : Above (σ.report i) w d := hj ▸ above_of_missing j hd
      simp [hit,hd,hw,price,he]
    simp only [hit,hw,hd,price,hn,ite_false]
    split <;> linarith
  linarith


variable [NeZero n]

lemma path_row (hl : 1 ≤ L) (hwd' : w ≠ d) (hw : w ≠ c) (hc : c ≠ d)
    (v : Witness σ L w c) (i : σ.voters) :
    let T := min v.M (v.x d)
    let A := v.x w - v.M
    A * ((1 + L) * hit (listed σ.report) w i) + (v.M - T) * price σ L w d i +
      T * (cmp σ w c i + L * (1 - cmp σ c d i)) -
      min A T * (L * rev σ w c d i) ≤
      v.x w - suffix (σ.report i) v.x w + L * inversion (σ.report i) v.x := by
  intro T A
  have hd : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
  have hs : suffix (σ.report i) v.x w ≤ v.x w := suffix_le (Or.inl rfl)
  have ht : T ≤ v.M := min_le_left _ _
  have ht' : T ≤ v.x d := min_le_right _ _
  have ht0 : 0 ≤ T := le_min v.nonneg (v.pos d)
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have he : A = v.x w - v.M := rfl
  have gap := suffix_gap (σ.report i) (x := v.x) (w := w)
  have lp : 0 ≤ L := by linarith
  have md (a : ℝ) (ha : a ≤ inversion (σ.report i) v.x) := mul_le_mul_of_nonneg_left ha lp
  have mh := (mul_le_mul_of_nonneg_left ht lp)
  have lht := mul_nonneg lp ht0
  have hb : T ≤ inversion (σ.report i) v.x ∨ Above (σ.report i) c d := by
    by_cases hh : Above (σ.report i) c d
    · exact Or.inr hh
    left
    by_cases hi : c ∈ listed σ.report i
    · have hdc := before hi hc hh
      linarith [inversion_ge (x := v.x) hdc,v.zero]
    · linarith [v.pay i c hi,v.zero]
  by_cases hi : w ∈ listed σ.report i
  · have cap := v.cap i hi
    have ga : A ≤ inversion (σ.report i) v.x := by linarith
    rw [hit,ite_eq_left hi,cmp,cmp,rev]
    by_cases h₁ : Above (σ.report i) w c
    · have hz := (suffix_le (x := v.x) (Or.inr h₁)).trans_eq v.zero
      have hnot : ¬ Above (σ.report i) c w := fun hh =>
        ((lt_rank i).mpr hh).not_ge ((lt_rank i).mpr h₁).le
      have hbig := md (A + v.M) (by linarith)
      simp only [h₁,hnot,ite_true,false_and,and_false,ite_false,price]
      have hm := mul_nonneg lp (sub_nonneg.mpr ht)
      split_ifs <;> linarith
    have hcw := before hi hw h₁
    have hci := above_mem hcw
    rw [ite_eq_right h₁]
    by_cases h₂ : Above (σ.report i) c d
    · have hnot : ¬ Above (σ.report i) d c := fun hh =>
        ((lt_rank i).mpr hh).not_ge ((lt_rank i).mpr h₂).le
      simp only [h₂,hnot,ite_true,and_false,ite_false,price]
      split
      next hwd =>
        have hz : suffix (σ.report i) v.x w ≤ T := le_min cap (suffix_le (Or.inr hwd))
        linarith [md (A + v.M - T) (by linarith)]
      next hwd =>
        rw [ite_eq_left (before hi hwd' hwd)]
        linarith [md A ga]
    have hdc := before hci hc h₂
    have hdw := (lt_rank i).mpr hdc |>.trans ((lt_rank i).mpr hcw)
    have hn : ¬ Above (σ.report i) w d := fun h => hdw.not_ge ((lt_rank i).mpr h).le
    rw [ite_eq_right h₂,price,ite_eq_right hn,ite_eq_left ((lt_rank i).mp hdw),
      ite_eq_left ⟨hi,hcw,hdc⟩]
    have gt := hb.resolve_right h₂
    rcases min_choice A T with hm|hm <;> rw [hm] <;> linarith [md A ga,md T gt]
  have hn : ¬ Above (σ.report i) w c := fun hh => hi (above_mem hh)
  have hn' : ¬ Above (σ.report i) w d := fun hh => hi (above_mem hh)
  simp only [hit,hi,cmp,hn,rev,ite_false,false_and,price,hn']
  by_cases hdi : d ∈ listed σ.report i
  · obtain ⟨j,_,hj⟩ := mem_map.mp hdi
    have h : Above (σ.report i) d w := hj ▸ above_of_missing j hi
    rw [ite_eq_left h]
    split
    · linarith [md 0 hd]
    next h₂ => linarith [md T (hb.resolve_right h₂)]
  rw [ite_eq_right (show ¬ Above (σ.report i) d w from fun h => hdi (above_mem h))]
  split
  · have hp := v.pay i d hdi
    have gg : v.M - T ≤ inversion (σ.report i) v.x := by
      rcases min_choice v.M (v.x d) with hm|hm <;> change T = _ at hm <;> linarith
    linarith [md _ gg]
  next h₂ =>
    have hi' : c ∉ listed σ.report i := by
      intro h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h
      exact h₂ (above_of_missing j hdi)
    linarith [md v.M (by linarith [v.pay i c hi',v.zero])]

lemma path_loss (hl : 1.2 ≤ L) (e : Edge σ L w c) (hc : c ≠ d)
    (hwd' : w ≠ d) (hB : 1 ≤ test σ L w d)
    (hu : step L (h σ c d) ≤ h σ w c) :
    (1 + L) * cov σ w - 1 + (h σ w c - step L (h σ c d)) < L * overlap σ w c d := by
  obtain ⟨v⟩ := witness hl e
  let T := min v.M (v.x d)
  let A := v.x w - v.M
  have ht : 0 ≤ T := le_min v.nonneg (v.pos d)
  have ht' : T ≤ v.M := min_le_left _ _
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have he : v.x w = A + v.M := by unfold A; ring
  have H := (mono σ (path_row (by linarith) hwd' (Cycles.ne hl e) hc v)).trans_lt v.loss
  simp only [avg_sub,avg_add,avg_mul,avg_const] at H
  change A * ((1 + L) * cov σ w) + (v.M - T) * test σ L w d +
    T * (h σ w c + L * (1 - h σ c d)) -
    min A T * (L * overlap σ w c d) < v.x w at H
  have H' : A * ((1 + L) * cov σ w - 1) + T * (h σ w c - step L (h σ c d)) <
      min A T * (L * overlap σ w c d) := by
    unfold step
    linarith only [he,H,mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht')]
  have hx : 0 ≤ (1 + L) * cov σ w - 1 := sub_nonneg.mpr e.1
  by_contra! hf
  linarith only [H',mul_le_mul_of_nonneg_left hf (le_min ha ht),
    mul_le_mul_of_nonneg_right (min_le_left A T) hx,
    mul_le_mul_of_nonneg_right (min_le_right A T) (sub_nonneg.mpr hu)]

lemma single (hl : 1.2 ≤ L) (hr : (1 + L) * r = 1)
    (e : Edge σ L w c) : h σ w c < step L (cov σ c) := by
  rw [cmp_eq (Cycles.ne hl e)]
  have hw : r ≤ cov σ w := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 + L by linarith)
    rw [hr]
    exact e.1
  by_contra! hf
  obtain ⟨_,x,hx,hc,hv⟩ := e
  exact hv.not_ge (real_test σ (by linarith) hr hw hx hc hf)

lemma heavy (hl : 1.2 ≤ L) (hr : (1 + L) * r = 1)
    (e : Edge σ L w c) : L - (1 + L) * cov σ c < pair σ w c := by
  have hh := single hl hr e
  rw [cmp_eq (Cycles.ne hl e)] at hh
  unfold step at hh
  linarith [(loss_bounds σ (mem_singleton_self c) w).2]

omit [NeZero n] in
lemma terminal (hl : 1.2 ≤ L) (hr : (1 + L) * r = 1) (hd : cov σ d < r) :
    L - 1 < L - (1 + L) * cov σ d := by
  linarith [mul_lt_mul_of_pos_left hd (show 0 < 1 + L by linarith)]

omit [NeZero n] in
lemma together (σ : Profile k n) (w d : Fin n) : pair σ w d + cov σ w ≤ 1 := by
  change share σ (fun i => (1 - hit (listed σ.report) w i) *
    (1 - hit (listed σ.report) d i)) + share σ (hit (listed σ.report) w) ≤ 1
  rw [← avg_add]
  apply le_trans _ (avg_const (σ := σ) 1).le
  apply mono
  intro i
  unfold hit
  split_ifs <;> norm_num

omit [NeZero n] in
lemma third (hk : k + 2 = n) (hw : w ≠ c) (hd : w ≠ d) (hc : c ≠ d) :
    pair σ c d ≤ h σ w c := by
  apply mono
  intro i
  by_cases hh : c ∉ listed σ.report i ∧ d ∉ listed σ.report i
  · have hi : w ∈ listed σ.report i := by
      by_contra he
      have hs : ({w,c,d} : Finset (Fin n)) ⊆ (listed σ.report i)ᶜ := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rw [mem_compl]
        rcases ha with rfl|rfl|rfl
        · exact he
        · exact hh.1
        · exact hh.2
      have hcap := card_le_card hs
      rw [card_compl] at hcap
      simp [hw,hd,hc,listed] at hcap
      omega
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    simp [hit,hh.1,hh.2,cmp,above_of_missing j hh.1]
  · push Not at hh
    by_cases hi : c ∈ listed σ.report i
    · simp [hit,hi,cmp]; split <;> norm_num
    · simp [hit,hh hi,cmp]; split <;> norm_num

/-- Sharp use of the cubic identity at the last two edges. -/
theorem last_two_weak (hk : k + 2 = n) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (e : Edge σ L w c) (hcd : c ≠ d) (hw : w ≠ d)
    (hh : h σ c d < step L (cov σ d)) (hd : cov σ d < r)
    (hq : pair σ w d ≤ L - (1 + L) * cov σ d) :
    cov σ w < 0.703 ∧ cov σ w + (1 + L) * h σ w c < L := by
  have hl : 1.2 ≤ L := by linarith
  obtain ⟨_,hr',_,hstep⟩ := parameters lo hi he hr
  have h₁ := step_lt (by linarith : 1 ≤ L) (hh.le.trans (step_lt (by linarith) hd.le))
  have hf : L - (1 + L) * cov σ d < pair σ c d := by
    rw [cmp_eq hcd] at hh
    unfold step at hh
    linarith [(loss_bounds σ (mem_singleton_self d) c).2]
  have h₂ := (terminal hl hr hd).trans hf
  have h₃ := third (σ := σ) hk (Cycles.ne hl e) hw hcd
  have hu : step L (h σ c d) ≤ h σ w c := by linarith
  have ht := path_loss hl e hcd hw (test_low (by linarith) hq) hu
  constructor
  · have hv := mul_le_mul_of_nonneg_left (overlap_end (σ := σ) (w := w) (c := c) (d := d))
      (show 0 ≤ L by linarith)
    have h4 := mul_le_mul_of_nonneg_left hd.le (show 0 ≤ L by linarith)
    by_contra! hn
    linarith only [hu,ht,hv,h4,hr,hr',lo,hi,
      mul_le_mul_of_nonneg_left hn (show 0 ≤ 1 + L by linarith),
      show 0.453 ≤ r by nlinarith]
  · have hv := mul_le_mul_of_nonneg_left (overlap_start (σ := σ) (w := w) (c := c) (d := d))
      (show 0 ≤ L by linarith)
    linarith only [h₁,hstep,ht,hv]

theorem last_two (hk : k + 2 = n) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (e : Edge σ L w c) (f : Edge σ L c d) (hd : cov σ d < r)
    (hq : pair σ w d ≤ L - (1 + L) * cov σ d) :
    cov σ w < 0.703 ∧ cov σ w + (1 + L) * h σ w c < L := by
  have hl : 1.2 ≤ L := by linarith
  have hw : w ≠ d := by
    rintro rfl
    exact no_pair hl e f
  exact last_two_weak hk lo hi he hr e (Cycles.ne hl f) hw (single hl hr f) hd hq

/-- One or two steps to low coverage. -/
def Near (σ : Profile k n) (L : ℝ) (w d : Fin n) :=
  Edge σ L w d ∨ ∃ c, Edge σ L w c ∧ Edge σ L c d

theorem bound (hk : k + 2 = n) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (hn : Near σ L w d) (hd : cov σ d < r) :
    cov σ w < 2 - L ∧ cov σ w < 0.703 + 0.45 * pair σ w d := by
  have hl : 1.2 ≤ L := by linarith
  by_cases hq : pair σ w d ≤ L - (1 + L) * cov σ d
  · rcases hn with e|⟨c,e,f⟩
    · exact (hq.not_gt (heavy hl hr e)).elim
    have ht := (last_two hk lo hi he hr e f hd hq).1
    constructor <;> linarith [pair_pos σ w d]
  · have hh := (terminal hl hr hd).trans (not_le.mp hq)
    constructor <;> linarith [together σ w d]

theorem select (hn : 7 ≤ n) (hk : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (σ : Profile k n) :
    ∃ w, r ≤ cov σ w ∧ ∀ d, cov σ d < r →
      (2 - L ≤ cov σ w ∨ 0.703 + 0.45 * pair σ w d ≤ cov σ w) := by
  classical
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have ht : ∑ a, cov σ a = (n : ℝ) - 2 := by
    change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hp.ne']
    have h' : (k : ℝ) + 2 = n := by exact_mod_cast hk
    linarith
  have cap (d) : ∑ w ∈ univ.erase d, pair σ w d = 1 - cov σ d := by
    unfold pair cov share
    rw [← sum_div, Omissions.joint_all σ.report hk]
    norm_num [sub_div, hp.ne',votes]
  have hr' := (parameters lo hi he hr).2.1
  by_contra! hf
  obtain ⟨a,_,ha⟩ := exists_max_image univ (cov σ) univ_nonempty
  have hat : r ≤ cov σ a := by
    have hh := sum_le_sum (s := univ) ha
    rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    by_contra! ha'
    linarith [mul_le_mul_of_nonneg_left (ha'.le.trans hr') (by positivity : (0:ℝ) ≤ n)]
  obtain ⟨d,hd,_⟩ := hf a hat
  have one (w) (hw : w ≠ d) : r ≤ cov σ w := by
    by_contra! hw'
    have tall (i) : cov σ i < 0.795 + (if i = d then -0.341 else 0) +
        (if i = w then -0.341 else 0) := by
      by_cases h : i = d
      · subst i
        rw [ite_eq_left rfl,ite_eq_right hw.symm]
        linarith
      by_cases h' : i = w
      · subst i
        rw [ite_eq_right h,ite_eq_left rfl]
        linarith
      rw [ite_eq_right h,ite_eq_right h']
      by_cases hm : r ≤ cov σ i
      · obtain ⟨j,hj,hij⟩ := hf i hm
        linarith [hij.1]
      · linarith
    have hs := sum_lt_sum_of_nonempty univ_nonempty fun i _ => tall i
    simp only [ht,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq',mem_univ,ite_true] at hs
    linarith
  have hall (w) (hw : w ∈ univ.erase d) : cov σ w < 0.703 + 0.45 * pair σ w d := by
    obtain ⟨j,hj,hij⟩ := hf w (one w (mem_erase.mp hw).1)
    have h : j = d := by
      by_contra hn
      exact hj.not_ge (one j hn)
    subst j
    exact hij.2
  have hs := sum_le_sum (s := univ.erase d) fun i hi => (hall i hi).le
  rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ d),card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (NeZero.one_le),Nat.cast_one,← mul_sum,cap] at hs
  rw [← add_sum_erase _ (cov σ) (mem_univ d)] at ht
  linarith

/-- There is always a high name with no directed path of length one
or two to any low name, even allowing different witnesses on each edge. -/
theorem escape (hn : 7 ≤ n) (hk : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (σ : Profile k n) :
    ∃ w, r ≤ cov σ w ∧ ∀ d, cov σ d < r → ¬ Near σ L w d := by
  obtain ⟨w,hw,h⟩ := select hn hk lo hi he hr σ
  refine ⟨w,hw,?_⟩
  intro d hd hh
  obtain ⟨ha,hb⟩ := bound hk lo hi he hr hh hd
  exact (h d hd).elim ha.not_ge hb.not_ge

/-- The same winner works for all radii with a low zero or a zero
that can itself be defeated using a low zero. -/
theorem guarantee (hn : 7 ≤ n) (hk : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (hr : (1 + L) * r = 1)
    (σ : Profile k n) :
    ∃ w, High σ L w ∧ ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∃ c, x c = 0 ∧ (cov σ c < r ∨ ∃ d, Edge σ L c d ∧ cov σ d < r)) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L) := by
  obtain ⟨w,hw,h⟩ := escape hn hk lo hi he hr σ
  have hh : High σ L w := by
    unfold High
    linarith [mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1 + L)]
  refine ⟨w,hh,?_⟩
  rintro x hx ⟨c,hc,hc'⟩
  by_contra! hf
  have e : Edge σ L w c := ⟨hh,x,hx,hc,hf⟩
  rcases hc' with hl|⟨d,hed,hd⟩
  · exact h c hl (Or.inl e)
  · exact h d hd (Or.inr ⟨c,e,hed⟩)

end TopKVoting.Paths
