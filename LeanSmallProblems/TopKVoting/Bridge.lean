module

public import LeanSmallProblems.TopKVoting.Link

/-! # Two omissions: a parameterized bound with a coverage gap -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Bridge
open Paper Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut

variable {k n : ℕ} {σ : Profile k n} {a b c : Fin n} {L t : ℝ}

/-- Sufficient for the capped ticket estimate. -/
def paid (L t : ℝ) := 9 - 5 * L ≤ (3 + L) * t

/-- The three conditions for propagating a weak comparison backwards. -/
def light (L t : ℝ) :=
  L * t ≤ 2 * L - 2 ∧ 2 ≤ (1 + L + L ^ 2) * (1 - t) ∧
    1 ≤ (L ^ 2 + L - 1) * (1 - t)

def Gap (σ : Profile k n) (L : ℝ) :=
  ∀ a, light L (cov σ a) ∨ paid L (cov σ a)

/-- Small omission mass is controlled by both uncapped inequalities.
There is no division by the winning radius. -/
lemma small {X A U D Z m : ℝ} (hm : m ≤ 0.4)
    (ha : 0 ≤ A) (hf : 4 / 3 * D < Z) (hg : X + U ≤ D + Z)
    (he : 2 * (Z - D) ≤ m * X) (hb : 2 * (Z - D) ≤ m * A + U)
    (hy : A * (1 - m) + (X - A) * (m / 2) ≤ X - Z) : False := by
  have h : (5 * X - 23 * A) * m + 10 * A < 2 * X := by
    linarith only [hy,hb,hg,hf]
  have hma := mul_le_mul_of_nonneg_left hm ha
  rcases le_total (23 * A) (5 * X) with hh|hh
  · have h₁ : 0.4 * X - 0.16 * A ≤ m * X := by
      linarith only [hb,hg,hf,he,hma]
    linarith only [h,h₁,hma,ha]
  · linarith only [h,ha,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hm)]

lemma cert {X A U D Z h : ℝ} (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) (ht : paid L t)
    (hx : 0 ≤ X) (ha : 0 ≤ A) (hax : A ≤ X) (hd : 0 ≤ D)
    (hf : L * D < Z) (hg : X + U ≤ D + Z)
    (he : 2 * (Z - D) ≤ (1 - t) * X) (hb : 2 * (Z - D) ≤ (1 - t) * A + U)
    (hz : A * t + (X - A) * h ≤ X - Z) (hs : 2 * (1 - t - h) ≤ 1 - t)
    (hc : 2 * Z ≤ 2 * ((1 - t) * A + t * (X - A)) + 3 * U) : False := by
  have hy : A * t + (X - A) * ((1 - t) / 2) ≤ X - Z :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (sub_nonneg.mpr hax))) hz
  by_cases hm : 1 - t ≤ 0.4
  · exact small hm ha ((mul_le_mul_of_nonneg_right lo hd).trans_lt hf) hg he hb
      (by simpa using hy)
  unfold paid at ht
  have hL : 0 ≤ L := by linarith
  have hg' := mul_le_mul_of_nonneg_left hg hL
  rcases le_total (2 * A) X with hA|hA
  · have base : 0 ≤ (3 - L) * (1 - t) - 2 * (3 - 2 * L) := by
      linarith only [lo,mul_nonneg (show 0 ≤ 3 - L by linarith) (show 0 ≤ 1 - t - 0.4 by linarith)]
    linarith only [hf,hg',mul_le_mul_of_nonneg_left hb hL,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ 3 - L by linarith),
      mul_nonneg base (sub_nonneg.mpr hA),mul_le_mul_of_nonneg_right ht ha]
  · have ht' : 0.5 ≤ t := by
      by_contra! he'
      linarith only [hi,ht,mul_le_mul_of_nonneg_left he'.le (show 0 ≤ 3 + L by linarith)]
    have hy' : (1 + t) * X ≤ 4 * (X - Z) := by
      linarith only [hy,mul_nonneg (show 0 ≤ 3 * t - 1 by linarith) (sub_nonneg.mpr hA)]
    have hc' : 2 * Z ≤ X + 3 * U := by
      linarith only [hc,mul_nonneg (show 0 ≤ 2 * t - 1 by linarith) (sub_nonneg.mpr hA)]
    linarith only [hf,hg',mul_le_mul_of_nonneg_left hc' hL,
      mul_le_mul_of_nonneg_left hy' (show 0 ≤ 3 + L by linarith),
      mul_le_mul_of_nonneg_right ht hx]


/-- For a weak comparison, retain the actual joint omission probability.
The source of the comparison need not be a genuine attacker. -/
def Protected (σ : Profile k n) (L : ℝ) (c : Fin n) :=
  ∀ b, b ≠ c → h σ b c < step L (cov σ c) →
    1 ≤ test σ L c b ∧ step L (h σ b c) ≤ pair σ b c ∧ 2 - L ≤ cov σ c + pair σ b c

def Covered (σ : Profile k n) (L : ℝ) :=
  ∀ c, Protected σ L c ∨ paid L (cov σ c)

lemma opposite (lo : 1 ≤ L) (hne : c ≠ a) :
    cov σ c - h σ a c + L * (1 - h σ a c) ≤ test σ L c a := by
  rw [← avg_const (σ := σ) 1,cov,h,← avg_sub,← avg_sub,← avg_mul,← avg_add]
  apply TwoOmissions.mono
  intro i
  by_cases hc : c ∈ listed σ.report i
  · have he := or_iff_not_imp_left.mpr (before hc hne)
    unfold price Paths.cmp hit
    rcases he with h|h <;> split_ifs <;> linarith
  unfold price Paths.cmp hit
  have hn : ¬ Above (σ.report i) c a := fun he => hc (above_mem he)
  split_ifs <;> linarith

lemma joint (hne : b ≠ c) : 1 - cov σ c - h σ b c ≤ pair σ b c := by
  rw [cmp_eq hne]
  exact (loss_bounds σ (mem_singleton_self c) b).2

lemma of_light (lo : 1 ≤ L) (hc : light L (cov σ c)) : Protected σ L c := by
  intro b hn he
  obtain ⟨h₁,h₂,h₃⟩ := hc
  have hq := joint (σ := σ) hn
  unfold step at *
  have hL := mul_le_mul_of_nonneg_left he.le (show 0 ≤ L by linarith)
  refine ⟨?_,?_,?_⟩
  · linarith only [opposite (σ := σ) lo hn.symm,h₃,he,hL]
  · linarith only [h₂,hq,hL,he]
  · linarith only [h₁,hq,he]

lemma of_gap (lo : 1 ≤ L) (hg : Gap σ L) : Covered σ L :=
  fun c => (hg c).imp_left (of_light lo)

variable [NeZero n]

lemma ticket_safe (hk : k + 2 = n) (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35)
    {S : Finset (Fin n)} {w : Fin n} (hw : w ∈ S) (ht : Mirror.Ticket σ S w)
    (hc : c ∈ S) (h : paid L (cov σ w)) (e : Edge σ L w c) : False := by
  obtain ⟨v⟩ := witness (by linarith) e
  obtain ⟨hx,ha,hax,_,hf,hg,he,hb,hz,hs⟩ :=
    Block.account_for hk hw ht hc (Cycles.ne (by linarith) e) v
  have hm := AllSizes.internal_le σ S w
  have hcap := Link.capped ht hc v
  dsimp only at hcap
  refine cert lo hi h hx ha hax ?_ hf hg
    (he.trans (mul_le_mul_of_nonneg_right hm hx))
    (hb.trans (add_le_add (mul_le_mul_of_nonneg_right hm ha) le_rfl)) hz (hs.trans hm) ?_
  · exact div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (by positivity)
  rw [sub_sub_cancel]
  exact hcap

lemma back (lo : 1.2 ≤ L) (hc : Protected σ L c) (e : Edge σ L c a) :
    step L (cov σ c) ≤ h σ a c := by
  by_contra! hh
  exact (AllSizes.weak_edge (by linarith) e).not_ge
    (hc a (Cycles.ne lo e).symm hh).1

lemma propagate (hk : k + 2 = n) (lo : 1.2 ≤ L) (hc : Protected σ L c)
    (hca : cov σ c ≤ cov σ a) (e : Edge σ L a b) (hb : b ≠ c)
    (hw : h σ b c < step L (cov σ c)) : h σ a c < step L (cov σ c) := by
  have hac : a ≠ c := by
    rintro rfl
    exact hw.not_ge (back lo hc e)
  obtain ⟨_,h₁,h₂⟩ := hc b hb hw
  have hm := third (σ := σ) hk (Cycles.ne lo e) hac hb
  by_contra! hh
  have htest : 1 ≤ test σ L a c :=
    le_of_not_gt fun he => hh.not_gt (AllSizes.weak_bound (by linarith) he)
  have hf := path_loss lo e hb hac htest (h₁.trans hm)
  unfold step at hf
  have hp : 0 ≤ L := by linarith
  have ho := Link.disjoint (σ := σ) (a := a) (b := b) (c := c)
  linarith only [hf,h₂,hca,hm,mul_le_mul_of_nonneg_left ho hp,
    mul_le_mul_of_nonneg_left (hw.le.trans hh) hp]

lemma incoming (lo : 1.2 ≤ L) (e : Edge σ L a b) : h σ a b < step L (cov σ b) :=
  AllSizes.weak_bound (by linarith) (AllSizes.weak_edge (by linarith) e)

/-- Remove a least-covered name while retaining all possible targets
of the surviving names. -/
lemma prune (hk : k + 2 = n) (lo : 1.2 ≤ L) (hp : Protected σ L c)
    (hca : cov σ c ≤ cov σ a) (hgood : step L (cov σ c) ≤ h σ a c)
    (e : Edge σ L a b) : b ≠ c ∧ step L (cov σ c) ≤ h σ b c := by
  have hn : b ≠ c := by
    rintro rfl
    exact (incoming lo e).not_ge hgood
  exact ⟨hn,le_of_not_gt fun he => hgood.not_gt (propagate hk lo hp hca e hn he)⟩

theorem acyclic (hk : k + 2 = n) (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35)
    (ok : Covered σ L) (S : Finset (Fin n)) : ¬ Bad σ L S := by
  classical
  intro bad
  let B := univ.filter fun T => Bad σ L T
  obtain ⟨U,hU,hmin⟩ := exists_min_image B Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have hu := (mem_filter.mp hU).2
  obtain ⟨c,hc,hcmin⟩ := exists_min_image U (cov σ) hu.1
  rcases ok c with hp|hp
  · let T := U.filter fun a => a ≠ c ∧ step L (cov σ c) ≤ h σ a c
    obtain ⟨d,hd,ed⟩ := hu.2 c hc
    have hl : 1.2 ≤ L := by linarith
    have bt : Bad σ L T := by
      refine ⟨⟨d,mem_filter.mpr ⟨hd,(Cycles.ne hl ed).symm,back hl hp ed⟩⟩,?_⟩
      intro a ha
      obtain ⟨hua,_,hs⟩ := mem_filter.mp ha
      obtain ⟨b,hb,e⟩ := hu.2 a hua
      exact ⟨b,mem_filter.mpr ⟨hb,prune hk hl hp (hcmin a hua) hs e⟩,e⟩
    have lt : T ⊂ U := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hc)).2.1 rfl⟩
    exact (card_lt_card lt).not_ge (hmin T (mem_filter.mpr ⟨mem_univ _,bt⟩))
  obtain ⟨w,hw,ht⟩ := Mirror.ticket σ hk (Pairs.size_one (by linarith) hu)
  obtain ⟨d,hd,e⟩ := hu.2 w hw
  exact ticket_safe hk lo hi hw ht hd
    (hp.trans (mul_le_mul_of_nonneg_left (hcmin w hw) (by linarith))) e

omit [NeZero n] in
lemma heavy (lo : 4 / 3 ≤ L) (hc : cov σ c < 3 / 7) (ha : 3 / 7 ≤ cov σ a)
    (e : h σ a c < step L (cov σ c)) :
    4 / 3 - (1 + 4 / 3) * cov σ c < pair σ a c := by
  have ne : a ≠ c := fun eq => hc.not_ge (eq ▸ ha)
  unfold step at e
  linarith only [joint (σ := σ) ne,e,mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ 1 - cov σ c by linarith)]

omit [NeZero n] in
/-- A low name can absorb at most one weak comparison from a high name. -/
lemma unique_low (hk : k + 2 = n) (lo : 4 / 3 ≤ L)
    (hc : cov σ c < (3 / 7)) (ha : (3 / 7) ≤ cov σ a) (hb : (3 / 7) ≤ cov σ b)
    (ea : h σ a c < step L (cov σ c)) (eb : h σ b c < step L (cov σ c)) : a = b := by
  classical
  by_contra hab
  have sub : ({a,b} : Finset _) ⊆ univ.erase c := by
    intro i hi
    rcases (by simpa using hi : i = a ∨ i = b) with rfl|rfl
    · exact mem_erase.mpr ⟨fun h => hc.not_ge (h ▸ ha),mem_univ _⟩
    · exact mem_erase.mpr ⟨fun h => hc.not_ge (h ▸ hb),mem_univ _⟩
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have cap : ∑ w ∈ univ.erase c, pair σ w c = 1 - cov σ c := by
    unfold pair cov share
    rw [← sum_div, Omissions.joint_all σ.report hk]
    norm_num [sub_div, hp.ne',votes]
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => pair σ i c)
    sub (fun i _ _ => pair_pos σ i c)
  rw [sum_pair hab,cap] at hs
  linarith only [hs,heavy lo hc ha ea,heavy lo hc hb eb,hc]

/-- Under simultaneous failure every high name has a weak comparison to
a low name. No bound on the length of a path is needed. -/
lemma reaches (hk : k + 2 = n) (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) (ok : Covered σ L)
    (bad : ∀ w, ENNReal.ofReal (1 + 2 * L) < worst σ w)
    (ha : (3 / 7) ≤ cov σ a) : ∃ c, cov σ c < (3 / 7) ∧ h σ a c < step L (cov σ c) := by
  classical
  by_contra! hcontra
  let S := univ.filter fun w => (3 / 7) ≤ cov σ w ∧
    ∀ c, cov σ c < (3 / 7) → step L (cov σ c) ≤ h σ w c
  apply acyclic hk lo hi ok S
  refine ⟨⟨a,mem_filter.mpr ⟨mem_univ _,ha,hcontra⟩⟩,?_⟩
  intro w hw
  obtain ⟨ht,htest⟩ := (mem_filter.mp hw).2
  have hf := bad w
  simp only [worst,lt_iSup_iff] at hf
  obtain ⟨x,hx,⟨b,hb⟩,hv⟩ := hf
  have e : Edge σ L w b :=
    ⟨(show 1 ≤ (1 + L) * (3 / 7 : ℝ) by linarith).trans
      (mul_le_mul_of_nonneg_left ht (by linarith)),x,hx,hb,hv⟩
  have hb' : (3 / 7) ≤ cov σ b :=
    le_of_not_gt fun hc => (incoming (by linarith) e).not_ge (htest b hc)
  refine ⟨b,mem_filter.mpr ⟨mem_univ _,hb',?_⟩,e⟩
  intro c hc
  have hp : Protected σ L c := (ok c).resolve_right (by
    unfold paid
    linarith only [hi,mul_le_mul_of_nonneg_left hc.le (show 0 ≤ 3 + L by linarith)])
  exact (prune hk (by linarith) hp (hc.le.trans ht) (htest c hc) e).2

/-- One winner for every target, with no control over the other radii. -/
theorem winner (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n)
    (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) (ok : Covered σ L) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  by_contra! bad
  let H := univ.filter fun i => (3 / 7) ≤ cov σ i
  have hcov (i : H) : (3 / 7) ≤ cov σ i.val := (mem_filter.mp i.property).2
  choose g hg hw using fun i : H => reaches hk lo hi ok bad (hcov i)
  have inj : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    apply unique_low hk lo (hg i) (hcov i) (hcov j) (hw i)
    rw [he]
    exact hw j
  have sub : univ.image g ⊆ Hᶜ := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_compl.mpr fun h => (hg i).not_ge (mem_filter.mp h).2
  have hs := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_compl,Fintype.card_fin] at hs
  have hc : 2 * (H.card : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * H.card ≤ n)
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have ht : ∑ a, cov σ a = (k : ℝ) := by
    change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hp.ne']
  have bound (i) : cov σ i < (3 / 7) + (if i ∈ H then 2 / 3 - (3 / 7) else 0) := by
    split
    · next h =>
      let j : H := ⟨i,h⟩
      linarith only [heavy lo (hg j) (hcov j) (hw j),hg j,together σ i (g j)]
    · next h =>
      simp only [H,mem_filter,mem_univ,true_and,not_le] at h
      simpa
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ => bound i
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin,ht] at hsum
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) + 2 = n := by exact_mod_cast hk
  linarith only [hn',hk',hsum,hc]

/-- The same winner works against all sinks. Transfers can be selected
separately after the sink is specified. -/
theorem flows (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n)
    (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) (ok : Covered σ L) :
    ∃ w, ∀ b, Flow.Feasible σ L w (Flow.unit b) := by
  obtain ⟨w,hw⟩ := winner σ hk hn lo hi ok
  exact ⟨w,(Flow.winner (by linarith : (0:ℝ) ≤ L)).mp (by rwa [← Biased.pointwise])⟩

/-- On this interval the other two inequalities follow from the first. -/
lemma light_iff (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) :
    light L t ↔ L * t ≤ 2 * L - 2 := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_,?_⟩⟩
  · apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
    have aux : L ^ 2 + L + 1 ≥ 0 := by nlinarith
    have hp : 0 ≤ (1.35 - L) * (L ^ 2 + 0.35 * L + 1.4725) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith only [hp,mul_le_mul_of_nonneg_left h aux]
  · apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
    have aux : L ^ 2 + L - 1 ≥ 0 := by nlinarith
    have hp : 0 ≤ (L - 1) * (2 - L ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith only [hp,mul_le_mul_of_nonneg_left h aux]

/-- Exact overlap condition for these two scalar certificates. -/
theorem overlap_iff (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → light L t ∨ paid L t) ↔ 6 + 5 * L ≤ 7 * L ^ 2 := by
  have hl : 0 < L := by linarith
  have hd : 0 < 3 + L := by linarith
  constructor
  · intro all
    let x := (2 * L - 2) / L
    let y := (9 - 5 * L) / (3 + L)
    have hxy : y ≤ x := by
      by_contra! e
      have hx : 0 ≤ x := div_nonneg (by linarith) hl.le
      have hy : y ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
      rcases all ((x + y) / 2) (by linarith) (by linarith) with h|h
      · have h' : (x + y) / 2 ≤ x := (le_div_iff₀ hl).mpr (by linarith [h.1])
        linarith
      · have h' : y ≤ (x + y) / 2 := (div_le_iff₀ hd).mpr (by unfold paid at h; linarith)
        linarith
    unfold x y at hxy
    linarith only [(div_le_div_iff₀ hd hl).mp hxy]
  · intro he t _ _
    rw [light_iff lo hi]
    unfold paid
    by_contra! h
    linarith only [he,mul_lt_mul_of_pos_left h.1 hd,mul_lt_mul_of_pos_left h.2 hl]

def budget : ℝ := (5 + Real.sqrt 193) / 14

lemma parameters : 4 / 3 ≤ budget ∧ budget ≤ 1.35 ∧ 6 + 5 * budget = 7 * budget ^ 2 := by
  unfold budget
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 193)
  have hp := Real.sqrt_nonneg 193
  refine ⟨?_,?_,?_⟩ <;> nlinarith

omit [NeZero n] in
theorem uniform (σ : Profile k n) : Gap σ budget := by
  obtain ⟨lo,hi,he⟩ := parameters
  intro a
  apply (overlap_iff lo hi).mpr he.le _ (cover_pos σ a)
  linarith only [together σ a a,pair_pos σ a a]

theorem upper (hk : k + 2 = n) (hn : 5 ≤ n) :
    Paper.W k n ≤ ENNReal.ofReal ((12 + Real.sqrt 193) / 7) := by
  obtain ⟨lo,hi,_⟩ := parameters
  rw [show (12 + Real.sqrt 193) / 7 = 1 + 2 * budget by unfold budget; ring,
    Flow.global_iff (by linarith)]
  exact fun σ => flows σ hk hn lo hi (of_gap (by linarith) (uniform σ))

theorem biased (hk : k + 2 = n) (hn : 5 ≤ n) :
    Biased.W k n ≤ ENNReal.ofReal ((12 + Real.sqrt 193) / 7) := by
  rw [Biased.global_eq]
  exact upper hk hn

/-- A refined test in the small gap at budget 4/3. -/
def Clear (σ : Profile k n) :=
  ∀ c, 1 / 2 < cov σ c → cov σ c < 7 / 13 →
    ∀ b, b ≠ c → h σ b c < step (4 / 3) (cov σ c) → h σ b c ≤ 1 / 3

omit [NeZero n] in
theorem clear (hc : Clear σ) : Covered σ (4 / 3) := by
  intro c
  by_cases ht : cov σ c ≤ 1 / 2
  · exact Or.inl (of_light (by norm_num) ((light_iff (by norm_num) (by norm_num)).mpr
      (by linarith)))
  by_cases hh : 7 / 13 ≤ cov σ c
  · right; unfold paid; linarith
  left
  intro b hn he
  have hb := hc c (by linarith) (by linarith) b hn he
  have hq := joint (σ := σ) hn
  have ho := opposite (σ := σ) (by norm_num : (1:ℝ) ≤ 4 / 3) hn.symm
  unfold step at *
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem at_four_thirds (hk : k + 2 = n) (hn : 5 ≤ n) (hc : Clear σ) :
    ∃ w, distortion σ w ≤ ENNReal.ofReal (11 / 3) := by
  obtain ⟨w,hw⟩ := winner σ hk hn (by norm_num) (by norm_num) (clear hc)
  refine ⟨w,?_⟩
  rwa [← Biased.pointwise,show (11 / 3 : ℝ) = 1 + 2 * (4 / 3) by norm_num]

omit [NeZero n] in
lemma counts (σ : Profile k n) (b c : Fin n) :
    ∃ p q : ℕ, cov σ c = p / (Fintype.card σ.voters : ℝ) ∧
      h σ b c = q / (Fintype.card σ.voters : ℝ) := by
  classical
  refine ⟨(univ.filter fun i => c ∈ listed σ.report i).card,
    (univ.filter fun i => Above (σ.report i) b c).card,?_,?_⟩
  · simp [cov,share,hit]
  · simp [h,share,Paths.cmp]

omit [NeZero n] in
/-- A simultaneous obstruction needs two integer counts in narrow intervals. -/
lemma obstruction (σ : Profile k n) (hf : ¬ Clear σ) :
    ∃ p q : ℕ, let m := Fintype.card σ.voters
               m < 2 * p ∧ 13 * p < 7 * m ∧ m < 3 * q ∧ 3 * q + m < 4 * p := by
  unfold Clear at hf
  push Not at hf
  obtain ⟨c,hc,ht,b,_,he,hq⟩ := hf
  obtain ⟨p,q,h₁,h₂⟩ := counts σ b c
  rw [h₁] at hc ht he
  rw [h₂] at he hq
  unfold step at he
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  field_simp at hc ht he hq
  refine ⟨p,q,?_⟩
  dsimp only
  exact_mod_cast (show (Fintype.card σ.voters : ℝ) < 2 * p ∧
      13 * (p : ℝ) < 7 * Fintype.card σ.voters ∧ (Fintype.card σ.voters : ℝ) < 3 * q ∧
      3 * (q : ℝ) + Fintype.card σ.voters < 4 * p by refine ⟨?_,?_,?_,?_⟩ <;> linarith)

theorem sixteen (hk : k + 2 = n) (hn : 5 ≤ n) (hm : Fintype.card σ.voters ≤ 16) :
    ∃ w, distortion σ w ≤ ENNReal.ofReal (11 / 3) := by
  apply at_four_thirds hk hn
  by_contra hf
  obtain ⟨p,q,hp⟩ := obstruction σ hf
  dsimp only at hp
  omega

/-- The parity and residue classes arise from 2p-m and 3q-m. -/
theorem small_electorate (hk : k + 2 = n) (hn : 5 ≤ n)
    (hm : let m := Fintype.card σ.voters
          m ≤ 16 ∨ (m % 2 = 0 ∧ m ≤ 26) ∨
          (m % 2 = 1 ∧ m ≤ 39 ∧ m % 3 ≠ 2)) :
    ∃ w, distortion σ w ≤ ENNReal.ofReal (11 / 3) := by
  apply at_four_thirds hk hn
  by_contra hf
  obtain ⟨p,q,hp⟩ := obstruction σ hf
  dsimp only at hp hm
  let m := Fintype.card σ.voters
  rcases hm with h|h|h
  · omega
  · have he : m + 2 ≤ 2 * p := by unfold m; omega
    unfold m at he
    omega
  · have hd : 2 * p = m + 1 := by
      have : 2 * p < m + 3 := by unfold m; omega
      unfold m at *
      omega
    have he : 3 * q = m + 1 := by unfold m at *; omega
    have hh : m % 3 = 2 := by omega
    exact h.2.2 hh

omit [NeZero n] in
/-- Algebra of the five-row ticket example. It reaches the exact scalar
boundary. The ballot realization and pairing are given in the note. -/
lemma ticket_table :
    let m := 1 - t
    let y := (1 + t) / 4
    let d := m / 2 + (t - m / 2) / 2 + m / 6
    let z := (t - m / 2) / 2 + 2 * m / 3 + m / 3
    z = 1 - y ∧ d = (5 + t) / 12 ∧ (z ≤ L * d ↔ paid L t) := by
  dsimp only [paid]
  refine ⟨by ring,by ring,?_⟩
  constructor <;> intro he <;> linarith

omit [NeZero n] in
/-- Algebra of a two-edge counterexample to backward propagation. -/
lemma path_table {u v : ℝ} :
    let q := 1 - t - u
    let d := 2 * q + (v - q) + (t - v) + v
    let z := (v - q) + 2 * (1 - t - v) + (t - v) + 2 * v
    z - L * d = 1 - L + u - L * (v - u) ∧
      1 - u - L * (1 - t) = step L t - u := by
  dsimp only [step]
  constructor <;> ring

/-- Cheapest of the two coverage certificates at one candidate. -/
def localCost (t : ℝ) := min (2 / (2 - t)) ((9 - 3 * t) / (5 + t))

omit [NeZero n] in
lemma cost_iff (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    localCost t ≤ L ↔ light L t ∨ paid L t := by
  rw [localCost,min_le_iff,div_le_iff₀ (show 0 < 2 - t by linarith),
    div_le_iff₀ (show 0 < 5 + t by linarith),light_iff lo hi]
  unfold paid
  exact or_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)

/-- Compute a rational common budget directly from the coverage vector. -/
def adaptive (σ : Profile k n) := max (4 / 3) (univ.sup' univ_nonempty fun c => localCost (cov σ c))

lemma adaptive_iff (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35) :
    adaptive σ ≤ L ↔ Gap σ L := by
  rw [adaptive,max_le_iff,and_iff_right lo,sup'_le_iff]
  simp only [mem_univ,forall_const]
  exact forall_congr' fun c => cost_iff lo hi (cover_pos σ c)
    (by linarith only [together σ c c,pair_pos σ c c])

theorem adaptive_bound (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n) :
    adaptive σ ≤ budget ∧ ∃ w, ∀ b, Flow.Feasible σ (adaptive σ) w (Flow.unit b) := by
  obtain ⟨lo,hi,_⟩ := parameters
  have ha := (adaptive_iff lo hi).mpr (uniform σ)
  have hl : 4 / 3 ≤ adaptive σ := le_max_left _ _
  exact ⟨ha,flows σ hk hn hl (ha.trans hi)
    (of_gap (by linarith) ((adaptive_iff hl (ha.trans hi)).mp le_rfl))⟩

end TopKVoting.Bridge
