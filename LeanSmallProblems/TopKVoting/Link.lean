module

public import LeanSmallProblems.TopKVoting.All
public import LeanSmallProblems.TopKVoting.Flow

/-! # Two omissions: capping the paired payments and propagating comparison shares -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Link
open Paper Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut

variable {k n : ℕ} {σ : Profile k n} {a b c : Fin n}

/-- Truncate both sides of the ticket comparison at the largest listed suffix.
On a missed ballot only the inversion at the paying ballot and at the
receiving ballot can contribute. -/
lemma capped [NeZero n] {S : Finset (Fin n)} {L : ℝ} (ht : Mirror.Ticket σ S a)
    (hc : c ∈ S) (v : Witness σ L a c) :
    let D i := inversion (σ.report i) v.x
    let Z i := suffix (σ.report i) v.x a
    let U i := (1 - hit (listed σ.report) a i) * D i
    2 * share σ Z ≤ 2 * ((1 - cov σ a) * (v.x a - v.M) + cov σ a * v.M) +
      3 * share σ U := by
  intro D Z U
  let Q i := min (D i) v.M
  let R i := Z i - (v.x a - v.M) * (1 - hit (listed σ.report) a i)
  have hd (i) : 0 ≤ D i := le_max_left _ _
  have hr (i) : R i ≤ v.M := by
    unfold R hit
    split
    next h => simpa [Z] using v.cap i h
    next => linarith [show Z i ≤ v.x a from suffix_le (Or.inl rfl)]
  have hr' (i) : R i ≤ Z i := by
    unfold R hit
    split <;> linarith [v.le]
  have hq (i) : Q i ≤ v.M * hit (listed σ.report) a i + U i := by
    unfold U hit
    split
    · simp [Q]
    · simp [Q]
  have h := ht (fun j => min (v.x j) v.M) Q R D (by
    intro i j _ hj
    exact le_min ((hr' i).trans (suffix_le (hj.imp_left Eq.symm))) (hr i)) (by
    intro i j d _ _ hd' he
    have hpay : v.M - v.x d ≤ D i := v.pay i d (mem_compl.mp hd')
    have h₁ : v.M - D i ≤ min (v.x d) v.M := le_min (by linarith) (by linarith [hd i])
    linarith [hr i]) (by
    intro i
    refine ⟨c,hc,fun j _ hj => min_le_min_right _ ?_⟩
    rcases hj with rfl|hj
    · rw [v.zero]; exact hd i
    · have hi := inversion_ge (x := v.x) hj
      rwa [v.zero,sub_zero] at hi)
  have hq' := TwoOmissions.mono σ hq
  change 2 * (share σ R - share σ Q) ≤ share σ U at h
  unfold R at h
  rw [avg_sub,avg_mul,avg_sub,avg_const] at h
  rw [avg_add,avg_mul] at hq'
  unfold cov
  linarith

lemma cert {X A U D Z t h : ℝ} (ht : 0.518 ≤ t)
    (hx : 0 ≤ X) (ha : 0 ≤ A) (hax : A ≤ X) (hu : 0 ≤ U)
    (hf : 1.35 * D < Z) (hg : X + U ≤ D + Z)
    (he : 2 * (Z - D) ≤ (1 - t) * X) (hb : 2 * (Z - D) ≤ (1 - t) * A + U)
    (hz : A * t + (X - A) * h ≤ X - Z) (hs : 2 * (1 - t - h) ≤ 1 - t)
    (hc : 2 * Z ≤ 2 * ((1 - t) * A + t * (X - A)) + 3 * U) : False := by
  have hy : A * t + (X - A) * ((1 - t) / 2) ≤ X - Z :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (sub_nonneg.mpr hax))) hz
  have hy' : (1 - t) * (33 * X - 153 * A) + 66 * A < 12 * X := by
    linarith only [hy,hb,hg,hf]
  rcases le_total (2 * A) X with h|h
  · rcases le_total (153 * A) (33 * X) with h'|h'
    · have hm : 0.37 * X ≤ (1 - t) * X := by
        linarith only [hb,he,hf,hg,h',hx,mul_le_mul_of_nonneg_right ht ha]
      have ht' : 0.37 ≤ 1 - t := by
        by_contra! h₀
        have hp : 0 < X := by
          by_contra! hz'
          have he' : X = 0 := le_antisymm hz' hx
          rw [he',mul_zero] at he
          linarith
        exact hm.not_gt (mul_lt_mul_of_pos_right h₀ hp)
      linarith only [hy',hx,ha,mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr h')]
    · linarith only [hy',hx,h,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h')]
  · linarith only [hy,hf,hg,hc,hx,h,
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 3 * A - X by linarith),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

variable [NeZero n]

/-- A particular ticket winner cannot fail against any target in its pool
once its own coverage reaches the cutoff. -/
lemma ticket_safe (hk : k + 2 = n) {S : Finset (Fin n)} {w : Fin n}
    (hw : w ∈ S) (ht : Mirror.Ticket σ S w) (hc : c ∈ S)
    (h : 0.518 ≤ cov σ w) (e : Edge σ 1.35 w c) : False := by
  obtain ⟨v⟩ := witness (by norm_num) e
  obtain ⟨hx,ha,hax,hu,hf,hg,he,hb,hz,hs⟩ :=
    Block.account_for hk hw ht hc (Cycles.ne (by norm_num) e) v
  have hm := AllSizes.internal_le σ S w
  have hcap := capped ht hc v
  dsimp only at hcap
  refine cert h hx ha hax hu hf hg
    (he.trans (mul_le_mul_of_nonneg_right hm hx))
    (hb.trans (add_le_add (mul_le_mul_of_nonneg_right hm ha) le_rfl)) hz (hs.trans hm) ?_
  rw [sub_sub_cancel]
  exact hcap

theorem thin (hk : k + 2 = n) {S : Finset (Fin n)} (bad : Bad σ 1.35 S) :
    ∃ w ∈ S, cov σ w < 0.518 := by
  obtain ⟨w,hw,ht⟩ := Mirror.ticket σ hk (Pairs.size_one (by norm_num) bad)
  obtain ⟨c,hc,e⟩ := bad.2 w hw
  exact ⟨w,hw,lt_of_not_ge fun h => ticket_safe hk hw ht hc h e⟩

omit [NeZero n] in
lemma disjoint : overlap σ a b c + h σ a c ≤ cov σ a := by
  rw [overlap,h,← avg_add]
  apply TwoOmissions.mono
  intro i
  rw [rev,Paths.cmp]
  split
  next he =>
    have hn : ¬ Above (σ.report i) a c := fun hh =>
      (lt_trans ((lt_rank i).mpr he.2.2) ((lt_rank i).mpr he.2.1)).not_ge ((lt_rank i).mpr hh).le
    rw [ite_eq_right hn,hit,ite_eq_left he.1,add_zero]
  next =>
    split
    next he => rw [hit,ite_eq_left (above_mem he),zero_add]
    next => unfold hit; split <;> norm_num

omit [NeZero n] in
lemma opposite (hne : c ≠ a) : cov σ c - h σ a c + 1.35 * (1 - h σ a c) ≤ test σ 1.35 c a := by
  rw [← avg_const (σ := σ) 1,cov,h,← avg_sub,← avg_sub,← avg_mul,← avg_add]
  apply TwoOmissions.mono
  intro i
  by_cases hc : c ∈ listed σ.report i
  · have he := or_iff_not_imp_left.mpr (before hc hne)
    unfold price Paths.cmp hit
    rcases he with h|h <;> split_ifs <;> norm_num
  unfold price Paths.cmp hit
  have hn : ¬ Above (σ.report i) c a := fun he => hc (above_mem he)
  split_ifs <;> norm_num

lemma back_share (hc : cov σ c ≤ 0.518) (e : Edge σ 1.35 c a) :
    step 1.35 (cov σ c) ≤ h σ a c := by
  by_contra! hh
  unfold step at hh
  linarith only [hc,hh,opposite (σ := σ) (Cycles.ne (by norm_num) e),
    AllSizes.weak_edge (by norm_num) e]

/-- A weak comparison share propagates, even when the weighted comparison
test does not. The terminal coverage is the potential along the path. -/
lemma propagate (hk : k + 2 = n) (hc : cov σ c ≤ 0.518) (hca : cov σ c ≤ cov σ a)
    (e : Edge σ 1.35 a b) (hb : b ≠ c) (hw : h σ b c < step 1.35 (cov σ c)) :
    h σ a c < step 1.35 (cov σ c) := by
  have hac : a ≠ c := by
    rintro rfl
    exact hw.not_ge (back_share hc e)
  have hq : 1 - cov σ c - h σ b c ≤ pair σ b c := by
    rw [cmp_eq hb]
    exact (loss_bounds σ (mem_singleton_self c) b).2
  have hm := hq.trans (third hk (Cycles.ne (by norm_num) e) hac hb)
  by_contra! hh
  have htest : 1 ≤ test σ 1.35 a c :=
    le_of_not_gt fun he => hh.not_gt (AllSizes.weak_bound (by norm_num) he)
  unfold step at hw hh
  have hu : step 1.35 (h σ b c) ≤ h σ a b := by unfold step; linarith
  have hf := path_loss (by norm_num) e hb hac htest hu
  unfold step at hf
  linarith only [hf,disjoint (σ := σ) (a := a) (b := b) (c := c),hc,hca,hw,hm,hh]

theorem acyclic (hk : k + 2 = n)
    (S : Finset (Fin n)) : ¬ Bad σ 1.35 S := by
  classical
  intro bad
  let B := univ.filter fun T => Bad σ 1.35 T
  obtain ⟨U,hU,hmin⟩ := exists_min_image B Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have hu := (mem_filter.mp hU).2
  obtain ⟨c,hc,hcmin⟩ := exists_min_image U (cov σ) hu.1
  obtain ⟨w,hw,ht⟩ := thin hk hu
  have hc' := (hcmin w hw).trans_lt ht
  let T := U.filter fun a => a = c ∨ step 1.35 (cov σ c) ≤ h σ a c
  obtain ⟨d,hd,ed⟩ := hu.2 c hc
  have sub : T ⊆ U := filter_subset _ _
  have bt : Bad σ 1.35 T := by
    refine ⟨⟨c,mem_filter.mpr ⟨hc,Or.inl rfl⟩⟩,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := hu.2 a (sub ha)
    refine ⟨b,mem_filter.mpr ⟨hb,?_⟩,e⟩
    by_cases h : b = c
    · exact Or.inl h
    right
    rcases (mem_filter.mp ha).2 with rfl|h'
    · exact back_share hc'.le e
    exact le_of_not_gt fun hw' => h'.not_gt (propagate hk hc'.le (hcmin a (sub ha)) e h hw')
  have he : T = U := eq_of_subset_of_card_le sub
    (hmin T (mem_filter.mpr ⟨mem_univ _,bt⟩))
  have bu : Bad σ 1.35 (U.erase c) := by
    refine ⟨⟨d,mem_erase.mpr ⟨(Cycles.ne (by norm_num) ed).symm,hd⟩⟩,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := hu.2 a (mem_erase.mp ha).2
    refine ⟨b,mem_erase.mpr ⟨?_,hb⟩,e⟩
    intro h
    subst b
    have hat : a ∈ T := he.symm ▸ (mem_erase.mp ha).2
    exact (single (by norm_num) (r := 20 / 47) (by norm_num) e).not_ge
      ((mem_filter.mp hat).2.resolve_left (mem_erase.mp ha).1)
  exact (card_erase_lt_of_mem hc).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_univ _,bu⟩))

omit [NeZero n] in
lemma heavy_share (hne : a ≠ c) (e : h σ a c < step 1.35 (cov σ c)) :
    1.35 - (1 + 1.35) * cov σ c < pair σ a c := by
  rw [cmp_eq hne] at e
  unfold step at e
  linarith only [e,(loss_bounds σ (mem_singleton_self c) a).2]

omit [NeZero n] in
/-- A low name can absorb at most one weak comparison from a high name. -/
lemma unique_low (hk : k + 2 = n)
    (hc : cov σ c < (20 / 47)) (ha : (20 / 47) ≤ cov σ a) (hb : (20 / 47) ≤ cov σ b)
    (ea : h σ a c < step 1.35 (cov σ c)) (eb : h σ b c < step 1.35 (cov σ c)) : a = b := by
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
  linarith only [hs,heavy_share (show a ≠ c from fun e => hc.not_ge (e ▸ ha)) ea,
    heavy_share (show b ≠ c from fun e => hc.not_ge (e ▸ hb)) eb,hc]

/-- Under simultaneous failure every high name has a weak comparison to
a low name. No bound on the length of a path is needed. -/
lemma reaches (hk : k + 2 = n)
    (bad : ∀ w, ENNReal.ofReal (1 + 2 * 1.35) < worst σ w)
    (ha : (20 / 47) ≤ cov σ a) : ∃ c, cov σ c < (20 / 47) ∧ h σ a c < step 1.35 (cov σ c) := by
  classical
  by_contra! hcontra
  let S := univ.filter fun w => (20 / 47) ≤ cov σ w ∧
    ∀ c, cov σ c < (20 / 47) → step 1.35 (cov σ c) ≤ h σ w c
  apply acyclic (σ := σ) hk S
  refine ⟨⟨a,mem_filter.mpr ⟨mem_univ _,ha,hcontra⟩⟩,?_⟩
  intro w hw
  obtain ⟨ht,htest⟩ := (mem_filter.mp hw).2
  have hf := bad w
  simp only [worst,lt_iSup_iff] at hf
  obtain ⟨x,hx,⟨b,hb⟩,hv⟩ := hf
  have e : Edge σ 1.35 w b :=
    ⟨(show (1 + 1.35) * (20 / 47 : ℝ) = 1 by norm_num).ge.trans
      (mul_le_mul_of_nonneg_left ht (by linarith)),x,hx,hb,hv⟩
  have hb' : (20 / 47) ≤ cov σ b :=
    le_of_not_gt fun hc => (single (by norm_num) (r := 20 / 47) (by norm_num) e).not_ge (htest b hc)
  refine ⟨b,mem_filter.mpr ⟨mem_univ _,hb',?_⟩,e⟩
  intro c hc
  have ne : b ≠ c := fun he => hc.not_ge (he ▸ hb')
  exact le_of_not_gt fun he => (htest c hc).not_gt
    (propagate hk (by linarith) (hc.le.trans ht) e ne he)

/-- One winner for every target, with no control over the other radii. -/
theorem winner (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (1 + 2 * 1.35) := by
  classical
  by_contra! bad
  let H := univ.filter fun i => (20 / 47) ≤ cov σ i
  have hi (i : H) : (20 / 47) ≤ cov σ i.val := (mem_filter.mp i.property).2
  choose g hg hw using fun i : H => reaches hk bad (hi i)
  have inj : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    apply unique_low hk (hg i) (hi i) (hi j) (hw i)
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
  have bound (i) : cov σ i < (20 / 47) + (if i ∈ H then 2 - 1.35 - (20 / 47) else 0) := by
    split
    · next h =>
      let j : H := ⟨i,h⟩
      have hj : i ≠ g j := fun he => (hg j).not_ge (he ▸ hi j)
      linarith only [heavy_share hj (hw j),hg j,together σ i (g j)]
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
theorem flows (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n) :
    ∃ w, ∀ b, Flow.Feasible σ 1.35 w (Flow.unit b) := by
  obtain ⟨w,hw⟩ := winner σ hk hn
  exact ⟨w,(Flow.winner (by norm_num : (0:ℝ) ≤ 1.35)).mp (by rwa [← Biased.pointwise])⟩

theorem upper (hk : k + 2 = n) (hn : 5 ≤ n) :
    Paper.W k n ≤ ENNReal.ofReal (37 / 10) := by
  rw [show (37 / 10 : ℝ) = 1 + 2 * 1.35 by norm_num,Flow.global_iff (by norm_num)]
  exact fun σ => flows σ hk hn

theorem biased (hk : k + 2 = n) (hn : 5 ≤ n) :
    Biased.W k n ≤ ENNReal.ofReal (37 / 10) := by
  rw [Biased.global_eq]
  exact upper hk hn

end TopKVoting.Link
