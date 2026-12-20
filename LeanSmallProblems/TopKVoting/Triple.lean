module

public import LeanSmallProblems.TopKVoting.Joint

/-! # Three simultaneous zeros when every ballot omits two candidates -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Triple
open Paper Linear Polar Biased TwoOmissions Cycles Cut
open Load (missing missing_card)

variable {k n : ℕ} {σ : Profile k n} {S T U : Finset (Fin n)} {w a : Fin n}

/-- Probability of an omission pair inside S meeting T. -/
def touch (σ : Profile k n) (S T : Finset (Fin n)) := mass σ S - mass σ (S \ T)

lemma touch_avg (σ : Profile k n) (S T : Finset (Fin n)) :
    touch σ S T = share σ (fun i =>
      if missing σ i ⊆ S ∧ (missing σ i ∩ T).Nonempty then 1 else 0) := by
  rw [touch,mass_avg,mass_avg,← avg_sub]
  congr 1
  ext i
  have h : missing σ i ⊆ S \ T ↔ missing σ i ⊆ S ∧ ¬ (missing σ i ∩ T).Nonempty := by
    constructor
    · intro e
      exact ⟨e.trans sdiff_subset,fun ⟨b,hb⟩ =>
        (mem_sdiff.mp (e (mem_inter.mp hb).1)).2 (mem_inter.mp hb).2⟩
    · rintro ⟨e,f⟩ b hb
      exact mem_sdiff.mpr ⟨e hb,fun ht => f ⟨b,mem_inter.mpr ⟨hb,ht⟩⟩⟩
  simp only [h]
  split_ifs <;> norm_num <;> tauto

lemma mono_touch (σ : Profile k n) (hs : S ⊆ U) (T : Finset (Fin n)) :
    touch σ S T ≤ touch σ U T := by
  rw [touch_avg,touch_avg]
  apply TwoOmissions.mono
  intro i
  split
  next h => rw [ite_eq_left (And.intro (h.1.trans hs) h.2)]
  next => split <;> norm_num

lemma drop (σ : Profile k n) (S T : Finset (Fin n)) (w : Fin n) :
    touch σ S T - (mass σ S - mass σ (S.erase w)) ≤ touch σ (S.erase w) T := by
  have h : S.erase w \ T ⊆ S \ T := fun _ hb =>
    mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hb).1).2,(mem_sdiff.mp hb).2⟩
  unfold touch
  linarith only [mass_mono σ h]

lemma split_touch (σ : Profile k n) (ha : a ∈ T) (S : Finset (Fin n)) :
    touch σ S T = mass σ S - mass σ (S.erase a) + touch σ (S.erase a) (T.erase a) := by
  have he : S.erase a \ T.erase a = S \ T := by
    ext b
    by_cases hb : b = a <;> simp [hb,ha]
  unfold touch
  rw [he]
  ring

variable [NeZero n]

lemma peel18 (hk : k + 2 = n) (h : Bad σ 1.2 S) :
    ∃ a ∈ S, 0.18 < mass σ S - mass σ (S.erase a) := by
  obtain ⟨T,ht,_,_,hd⟩ := Load.dense_core σ hk (size le_rfl h) le_rfl h.2
  have hh : 2 * mass σ T ≤ ∑ a ∈ T, (mass σ S - mass σ (S.erase a)) := by
    simp_rw [loss]
    rw [mass_avg,← avg_mul]
    unfold share
    rw [← sum_div,sum_comm (s := T)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    by_cases hi : missing σ i ⊆ T
    · simp only [hi,hi.trans ht,ite_true]
      rw [sum_boole,show T.filter (fun a => a ∈ missing σ i) = missing σ i from
        Subset.antisymm (fun _ ha => (mem_filter.mp ha).2)
          (fun _ ha => mem_filter.mpr ⟨hi ha,ha⟩),missing_card σ hk]
      norm_num
    · rw [ite_eq_right hi,mul_zero]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_contra! he
  have hc := hh.trans (sum_le_sum (s := T) (fun a ha => he a (ht ha)))
  rw [sum_const,nsmul_eq_mul,mass,← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
  change _ < (1 + (1.2 : ℝ)) * (inside σ T).card at hd
  nlinarith [show 0 ≤ (Fintype.card σ.voters : ℝ) * T.card by positivity]

/-- Delete a maximum residual degree vertex only while every remaining
winner has an internal target. The two bounds hold for all subsets of
targets of the final winner, even if the individual witnesses differ. -/
theorem select (hk : k + 2 = n) (σ : Profile k n) (hs : S.Nonempty) :
    ∃ w ∈ S, ∀ T ⊆ S, (∀ c ∈ T, Edge σ 1.2 w c) →
      0.18 * T.card ≤ touch σ S T ∧
      0.18 * (2.2 * T.card - 1) ≤ 1.2 * touch σ S T + touch σ (S.erase w) T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hb : Bad σ 1.2 S
    · obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun v => mass σ S - mass σ (S.erase v)) hs
      obtain ⟨b,hb',hd⟩ := peel18 hk hb
      have h₁ := hd.trans_le (hmax b hb')
      have hne : (S.erase a).Nonempty := by
        have hh := size le_rfl hb
        rw [← card_pos,card_erase_of_mem ha]; omega
      obtain ⟨w,hw,hh⟩ := ih _ (erase_ssubset ha) hne
      refine ⟨w,(mem_erase.mp hw).2,fun T ht he => ?_⟩
      by_cases hat : a ∈ T
      · have ht' : T.erase a ⊆ S.erase a := fun c hc =>
          mem_erase.mpr ⟨(mem_erase.mp hc).1,ht (mem_erase.mp hc).2⟩
        have hc := (hh (T.erase a) ht' (fun c hc => he c (mem_erase.mp hc).2)).1
        have hcard : ((T.erase a).card : ℝ) + 1 = T.card := by
          exact_mod_cast card_erase_add_one hat
        have hd' := drop σ S T w
        have hm := hmax w (mem_erase.mp hw).2
        have he' := split_touch σ hat S
        constructor <;> linarith only [hc,hcard,hd',hm,he',h₁]
      · have ht' : T ⊆ S.erase a := fun c hc =>
          mem_erase.mpr ⟨by rintro rfl; contradiction,ht hc⟩
        have h' := hh T ht' he
        have sub : (S.erase a).erase w ⊆ S.erase w := fun c hc =>
          mem_erase.mpr ⟨(mem_erase.mp hc).1,(mem_erase.mp (mem_erase.mp hc).2).2⟩
        have h₁' := mono_touch σ (erase_subset a S) T
        exact ⟨h'.1.trans h₁',h'.2.trans (add_le_add
          (mul_le_mul_of_nonneg_left h₁' (by norm_num)) (mono_touch σ sub T))⟩
    · obtain ⟨w,hw,h⟩ : ∃ w ∈ S, ∀ c ∈ S, ¬ Edge σ 1.2 w c := by
        by_contra! e
        exact hb ⟨hs,e⟩
      refine ⟨w,hw,fun T ht he => ?_⟩
      have hem : T = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => h c (ht hc) (he c hc)
      subst T
      norm_num [touch]

def fee (σ : Profile k n) (w : Fin n) (Z : Finset (Fin n)) (i : σ.voters) :=
  if (missing σ i ∩ Z).Nonempty then 1.2 + hit (listed σ.report) w i else 0

/-- An omitted zero costs the common maximum M even on ballots omitting w.
We must use the very same x for all zeros in Z. -/
lemma fee_lt (hw : High σ 1.2 w) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {Z : Finset (Fin n)} (hz : ∀ c ∈ Z, x c = 0)
    (hf : ENNReal.ofReal (1 + 2 * 1.2) < Biased.value σ x w) :
    share σ (fee σ w Z) < 1 := by
  let g (i : σ.voters) := if w ∈ listed σ.report i then suffix (σ.report i) x w else 0
  obtain ⟨j,_,hj⟩ := exists_max_image univ g univ_nonempty
  have hm : 0 ≤ g j := by
    unfold g; split
    · exact le_inf' _ _ fun a _ => hx a
    exact le_rfl
  have hl : g j ≤ x w := by
    unfold g; split
    · exact suffix_le (Or.inl rfl)
    exact hx _
  have hi (i) :
      (x w - g j) * ((1 + 1.2) * hit (listed σ.report) w i) + g j * fee σ w Z i ≤
      x w - (suffix (σ.report i) x w - 1.2 * inversion (σ.report i) x) := by
    have hd : 0 ≤ inversion (σ.report i) x := le_max_left _ _
    have hs : suffix (σ.report i) x w ≤ x w := suffix_le (Or.inl rfl)
    have hg := suffix_gap (σ.report i) (x := x) (w := w)
    unfold fee
    split
    next h =>
      obtain ⟨c,hc⟩ := h
      have hc' := mem_inter.mp hc
      have hc₀ := hz c hc'.2
      have hci : c ∉ listed σ.report i := mem_compl.mp hc'.1
      by_cases hwi : w ∈ listed σ.report i
      · rw [hit,ite_eq_left hwi]
        obtain ⟨l,_,he⟩ := mem_map.mp hwi
        have ha : Above (σ.report i) w c := he ▸ above_of_missing l hci
        linarith only [suffix_le (x := x) (Or.inr ha),inversion_ge (x := x) ha,hc₀]
      rw [hit,ite_eq_right hwi]
      have hm' : g j ≤ inversion (σ.report i) x := by
        unfold g; split
        next hwj => exact pay σ hwj hci hc₀
        next => exact hd
      linarith
    next =>
      by_cases hwi : w ∈ listed σ.report i
      · rw [hit,ite_eq_left hwi]
        have he := hj i (mem_univ _)
        rw [show g i = suffix (σ.report i) x w from ite_eq_left hwi] at he
        linarith
      rw [hit,ite_eq_right hwi]
      linarith
  have hp := lt_of_not_ge (mt (Joint.test (σ := σ) (w := w)
    (by norm_num : (0 : ℝ) ≤ 1.2) hx).mpr hf.not_ge)
  have he := TwoOmissions.mono σ hi
  rw [avg_add,avg_mul,avg_mul,avg_mul,avg_sub,avg_const] at he
  unfold Joint.margin at hp
  unfold High cov at hw
  by_contra! hn
  linarith only [he,hp,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hn hm]

omit [NeZero n] in
/-- Charge omitted low-coverage zeros separately on ballots not internal to H. -/
lemma fee_ge (hk : k + 2 = n) {H Z : Finset (Fin n)} (hw : w ∉ Z) :
    1.1 * (∑ a ∈ Z \ H, (1 - cov σ a)) +
      (1.2 * touch σ H (Z ∩ H) + touch σ (H.erase w) (Z ∩ H)) ≤ share σ (fee σ w Z) := by
  let B := Z \ H
  have eq : ∑ a ∈ B, (1 - cov σ a) = share σ (fun i => ((missing σ i ∩ B).card : ℝ)) := by
    have id (a : Fin n) : 1 - cov σ a = share σ (fun i => 1 - hit (listed σ.report) a i) := by
      rw [avg_sub,avg_const,cov]
    simp_rw [id]
    unfold share
    rw [← sum_div,sum_comm (s := B)]
    congr 1
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [inter_comm,← filter_mem_eq_inter,← sum_boole]
    apply sum_congr rfl
    intro a _
    by_cases ha : a ∈ listed σ.report i <;> simp [ha,hit,Load.missing]
  rw [eq,touch_avg,touch_avg,← avg_mul,← avg_mul,← avg_add,← avg_add]
  apply TwoOmissions.mono
  intro i
  have hs : missing σ i ⊆ H.erase w ↔ missing σ i ⊆ H ∧ w ∈ listed σ.report i := by
    constructor
    · intro h
      refine ⟨h.trans (erase_subset _ _),?_⟩
      by_contra h'
      exact (mem_erase.mp (h (mem_compl.mpr h'))).1 rfl
    · rintro ⟨h,h'⟩ a ha
      exact mem_erase.mpr ⟨by rintro rfl; exact mem_compl.mp ha h',h ha⟩
  have sub : missing σ i ∩ B ⊆ missing σ i ∩ Z :=
    inter_subset_inter (Subset.refl _) sdiff_subset
  unfold fee hit
  simp only [hs]
  by_cases h : missing σ i ⊆ H
  · have he : missing σ i ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
      (mem_sdiff.mp (mem_inter.mp ha).2).2 (h (mem_inter.mp ha).1)
    have h' : missing σ i ∩ (Z ∩ H) = missing σ i ∩ Z := by
      ext a
      simp only [mem_inter]
      exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,h t.1⟩⟩
    simp only [he,h',h,true_and,card_empty,Nat.cast_zero]
    split_ifs <;> norm_num <;> tauto
  simp only [h,false_and,ite_false]
  by_cases hh : (missing σ i ∩ Z).Nonempty
  · rw [ite_eq_left hh]
    split
    · have hc := card_le_card (inter_subset_left (s₁ := missing σ i) (s₂ := B))
      rw [missing_card σ hk] at hc
      linarith [show ((missing σ i ∩ B).card : ℝ) ≤ 2 by exact_mod_cast hc]
    next hwi =>
      have ht : missing σ i ∩ B ⊆ (missing σ i).erase w := fun a ha =>
        mem_erase.mpr ⟨by rintro rfl; exact hw (mem_inter.mp (sub ha)).2,(mem_inter.mp ha).1⟩
      have hc := card_le_card ht
      rw [card_erase_of_mem (show w ∈ missing σ i from mem_compl.mpr hwi),missing_card σ hk] at hc
      linarith [show ((missing σ i ∩ B).card : ℝ) ≤ 1 by exact_mod_cast (show
        (missing σ i ∩ B).card ≤ 1 by omega)]
  have he : missing σ i ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun a ha => hh ⟨a,sub ha⟩)
  simp [he,hh]

/-- One winner handles all choices of at least three simultaneous zeros.
There is no binary restriction on the other coordinates. -/
theorem three (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n) :
    ∃ w, ∀ Z : Finset (Fin n), 3 ≤ Z.card → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, x a = 0) → Biased.value σ x w ≤ ENNReal.ofReal 3.4 := by
  classical
  let H := univ.filter (High σ 1.2)
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have hn' : H.Nonempty := by
    have hc : ∑ a, cov σ a = (k : ℝ) := by
      change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
      rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
        mul_comm, mul_div_cancel_right₀ _ hp.ne']
    by_contra he
    have hh (a : Fin n) (_ : a ∈ univ) : cov σ a ≤ 0.46 := by
      by_contra! h
      exact he ⟨a,mem_filter.mpr ⟨mem_univ _,show High σ 1.2 a by unfold High; linarith⟩⟩
    have hs := sum_le_sum hh
    rw [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    linarith [show (k : ℝ) + 2 = n by exact_mod_cast hk,show (4 : ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨w,hw,h⟩ := select hk σ hn'
  have hi : High σ 1.2 w := (mem_filter.mp hw).2
  refine ⟨w,fun Z hz x hx hx' => ?_⟩
  by_contra! hf
  rw [show (3.4 : ℝ) = 1 + 2 * 1.2 by norm_num] at hf
  have he (c) (hc : c ∈ Z) : Edge σ 1.2 w c := ⟨hi,x,hx,hx' c hc,hf⟩
  have hw' : w ∉ Z := fun hh => ne le_rfl (he w hh) rfl
  have h₁ := (h (Z ∩ H) inter_subset_right (fun c hc => he c (mem_inter.mp hc).1)).2
  have h₂ := (fee_ge (H := H) hk hw').trans_lt (fee_lt hi hx hx' hf)
  have h₃ : ∑ _a ∈ Z \ H, (0.54 : ℝ) ≤ ∑ a ∈ Z \ H, (1 - cov σ a) := by
    apply sum_le_sum
    intro a ha
    by_contra! hh
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr
      ⟨mem_univ _,show High σ 1.2 a by unfold High; linarith⟩)
  rw [sum_const,nsmul_eq_mul] at h₃
  have h₄ : (3 : ℝ) ≤ ((Z \ H).card : ℝ) + (Z ∩ H).card := by
    exact_mod_cast (show 3 ≤ (Z \ H).card + (Z ∩ H).card by
      rw [card_sdiff_add_card_inter]; exact hz)
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ ((Z \ H).card : ℝ) by positivity]

/-- Every face generated by three or more names meets the winner's price polytope. -/
theorem faces (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n) :
    ∃ w, ∀ Z : Finset (Fin n), 3 ≤ Z.card →
      ∃ p ∈ convexHull ℝ (Set.range (Joint.row σ 1.2 w)),
        Joint.Supported Z p ∧ ∀ i, 0 ≤ p i := by
  obtain ⟨w,hw⟩ := three hk hn σ
  refine ⟨w,fun Z hz => ?_⟩
  have h := hw Z hz
  rw [show (3.4 : ℝ) = 1 + 2 * 1.2 by norm_num] at h
  obtain ⟨p,hp,hs,he⟩ := (Joint.common_zero (by norm_num : (0 : ℝ) ≤ 1.2)).mp h
  exact ⟨p,(Joint.price_hull (by norm_num)).mp hp,hs,he⟩

/-- The same winner works for every L. All three radii can vary independently. -/
theorem near (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n) :
    ∃ w, ∀ L : ℝ, 1.2 ≤ L → ∀ Z : Finset (Fin n), 3 ≤ Z.card →
      ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, (1 + L) * x a ≤ (L - 1.2) * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L) := by
  obtain ⟨w,hw⟩ := faces hk hn σ
  refine ⟨w,fun L hl Z hz x hx hh => ?_⟩
  obtain ⟨p,hp,hs,hn'⟩ := hw Z hz
  have he := (Joint.price_hull (by norm_num : (0 : ℝ) ≤ 1.2)).mpr hp
  have h₁ : (1 + L) * Joint.margin σ 1.2 w x ≤ (L - 1.2) * x w := by
    apply (mul_le_mul_of_nonneg_left (he.2 x) (by linarith : 0 ≤ 1 + L)).trans
    rw [mul_sum]
    calc
      _ ≤ ∑ i, p i * ((L - 1.2) * x w) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ Z
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hh i hi) (hn' i)
        simp [hs i hi]
      _ = _ := by rw [← sum_mul,he.1,one_mul]
  have h₂ : x w ≤ share σ (fun i => suffix (σ.report i) x w) +
      share σ (fun i => inversion (σ.report i) x) := by
    rw [← avg_add]
    refine (avg_const (σ := σ) (x w)).ge.trans ?_
    apply TwoOmissions.mono
    intro i
    exact sub_le_iff_le_add'.mp (suffix_gap (σ.report i))
  apply (Joint.test (by linarith) hx).mpr
  rw [Joint.margin,avg_sub,avg_mul] at h₁ ⊢
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)]

end TopKVoting.Triple
