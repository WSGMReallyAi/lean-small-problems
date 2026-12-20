module

public import LeanSmallProblems.TopKVoting.Triple

/-! # Joint bounds for any number of small radii, including two

A fixes the winner. Both the distortion parameter L and the tested set Z
can vary after that choice. -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Pairs
open Paper Linear Polar Biased TwoOmissions Cycles Cut
open Load (missing missing_card)
open Triple (touch touch_avg mono_touch split_touch drop)

variable {k n : ℕ} {σ : Profile k n} {S T U : Finset (Fin n)} {w a c : Fin n}
  {A L d : ℝ}

def costAt (σ : Profile k n) (w : Fin n) (L : ℝ) (P : σ.voters → Prop)
    [DecidablePred P] (i : σ.voters) :=
  if P i then L + hit (listed σ.report) w i else 0

variable [NeZero n]

lemma event_rows (hl : 0 ≤ L)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (P : σ.voters → Prop) [DecidablePred P]
    (hP : ∀ i, P i → ∃ c, x c = 0 ∧
      (w ∈ listed σ.report i → Above (σ.report i) w c) ∧
      (w ∉ listed σ.report i → c ∉ listed σ.report i)) :
    ∃ M, 0 ≤ M ∧ M ≤ x w ∧ ∀ i,
      (x w - M) * ((1 + L) * hit (listed σ.report) w i) + M * costAt σ w L P i ≤
      x w - (suffix (σ.report i) x w - L * inversion (σ.report i) x) := by
  let g (i : σ.voters) := if w ∈ listed σ.report i then suffix (σ.report i) x w else 0
  obtain ⟨j,_,hj⟩ := exists_max_image univ g univ_nonempty
  have hm : 0 ≤ g j := by
    unfold g; split
    · exact le_inf' _ _ fun a _ => hx a
    exact le_rfl
  have hle : g j ≤ x w := by
    unfold g; split
    · exact suffix_le (Or.inl rfl)
    exact hx _
  have hi (i) :
      (x w - g j) * ((1 + L) * hit (listed σ.report) w i) + g j * costAt σ w L P i ≤
      x w - (suffix (σ.report i) x w - L * inversion (σ.report i) x) := by
    have hd : 0 ≤ inversion (σ.report i) x := le_max_left _ _
    have hs : suffix (σ.report i) x w ≤ x w := suffix_le (Or.inl rfl)
    have hg := suffix_gap (σ.report i) (x := x) (w := w)
    unfold costAt
    split
    next h =>
      obtain ⟨c,hc₀,hc,hci⟩ := hP i h
      by_cases hwi : w ∈ listed σ.report i
      · rw [hit,ite_eq_left hwi]
        have ha := hc hwi
        have h₁ := (suffix_le (x := x) (Or.inr ha)).trans_eq hc₀
        have h₂ := inversion_ge (x := x) ha
        rw [hc₀,sub_zero] at h₂
        linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hl]
      rw [hit,ite_eq_right hwi]
      have hm' : g j ≤ inversion (σ.report i) x := by
        unfold g; split
        next hwj => exact pay σ hwj (hci hwi) hc₀
        next => exact hd
      linarith only [hs,mul_le_mul_of_nonneg_left hm' hl]
    next =>
      by_cases hwi : w ∈ listed σ.report i
      · rw [hit,ite_eq_left hwi]
        have he := hj i (mem_univ _)
        rw [show g i = suffix (σ.report i) x w from ite_eq_left hwi] at he
        nlinarith only [he,mul_le_mul_of_nonneg_left (show x w - g j ≤
          inversion (σ.report i) x by linarith only [he,hg]) hl]
      rw [hit,ite_eq_right hwi]
      nlinarith
  exact ⟨g j,hm,hle,hi⟩

/-- Charge any event on which a listed winner precedes a zero, or an
omitted winner shares the omission with a zero. -/
lemma event_bound (hl : 1 ≤ L) {q : ℝ} (hw : q ≤ (1 + L) * cov σ w)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (P : σ.voters → Prop) [DecidablePred P]
    (hP : ∀ i, P i → ∃ c, x c = 0 ∧
      (w ∈ listed σ.report i → Above (σ.report i) w c) ∧
      (w ∉ listed σ.report i → c ∉ listed σ.report i))
    (hq : q ≤ share σ (costAt σ w L P)) :
    Joint.margin σ L w x ≤ (1 - q) * x w := by
  obtain ⟨M,hm,hl,hi⟩ := event_rows (by linarith : 0 ≤ L) hx P hP
  have he := TwoOmissions.mono σ hi
  rw [avg_add,avg_mul,avg_mul,avg_mul,avg_sub,avg_const] at he
  unfold Joint.margin
  unfold cov at hw
  linarith only [he,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hq hm]

lemma event_lt (hl : 1 ≤ L) (hw : High σ L w) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hf : ENNReal.ofReal (1 + 2 * L) < Biased.value σ x w)
    (P : σ.voters → Prop) [DecidablePred P]
    (hP : ∀ i, P i → ∃ c, x c = 0 ∧
      (w ∈ listed σ.report i → Above (σ.report i) w c) ∧
      (w ∉ listed σ.report i → c ∉ listed σ.report i)) :
    share σ (costAt σ w L P) < 1 := by
  by_contra! h
  apply hf.not_ge
  apply (Joint.test (by linarith) hx).mpr
  simpa using event_bound hl (q := 1) hw hx P hP h

lemma edge_ne (hl : 1 ≤ L) (e : Edge σ L w c) : w ≠ c := by
  obtain ⟨_,x,hx,hc,hf⟩ := e
  intro h
  exact hf.not_ge ((Joint.test (by linarith) hx).mpr
    ((Joint.ceiling (by linarith)).trans (by rw [h,hc])))

open Classical in
def payDuel (σ : Profile k n) (L : ℝ) (w c : Fin n) :=
  costAt σ w L (fun i => ¬ Above (σ.report i) c w)

lemma duel_lt (hl : 1 ≤ L) (e : Edge σ L w c) :
    share σ (payDuel σ L w c) < 1 := by
  classical
  have ne := edge_ne hl e
  obtain ⟨hw,x,hx,hc,hf⟩ := e
  unfold payDuel
  apply event_lt hl hw hx hf
  intro i h
  refine ⟨c,hc,?_,?_⟩
  · intro hi
    by_contra hbad
    exact h (before hi ne hbad)
  intro hi hc'
  obtain ⟨l,_,rfl⟩ := mem_map.mp hc'
  exact h (above_of_missing l hi)

lemma no_two (hl : 1 ≤ L) (e : Edge σ L w c) (f : Edge σ L c w) : False := by
  have hh : 2 ≤ share σ (payDuel σ L w c) + share σ (payDuel σ L c w) := by
    rw [← avg_add]
    refine (avg_const (σ := σ) 2).ge.trans ?_
    apply TwoOmissions.mono
    intro i
    unfold payDuel costAt
    by_cases h : Above (σ.report i) w c
    · have h' : ¬ Above (σ.report i) c w := fun hh =>
        ((lt_rank i).mpr h).not_ge ((lt_rank i).mpr hh).le
      simp [h,h',hit,above_mem h]
      linarith
    by_cases h' : Above (σ.report i) c w
    · simp [h,h',hit,above_mem h']
      linarith
    simp only [h,h',not_false_eq_true,ite_true,hit]
    split_ifs <;> linarith
  linarith [duel_lt hl e,duel_lt hl f]

lemma size_one (hl : 1 ≤ L) (h : Bad σ L S) : 3 ≤ S.card := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb,e⟩ := h.2 a ha
  obtain ⟨c,hc,f⟩ := h.2 b hb
  have hab := edge_ne hl e
  have hbc := edge_ne hl f
  have hac : a ≠ c := by rintro rfl; exact no_two hl e f
  have hh : ({a,b,c} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  simpa [hab,hac,hbc] using card_le_card hh

lemma dense_step (hk : k + 2 = n) (ha : 1 ≤ A) (hquota : (1 + A) * d ≤ 2 * (A - 1))
    (h : Bad σ A S) :
    ∃ a ∈ S, d < mass σ S - mass σ (S.erase a) := by
  have hs := size_one ha h
  have fail : ¬ ∀ T ⊆ S, (1 + A) * Load.burden σ T ≤
      (A - 1) * (Fintype.card σ.voters * (T.card : ℝ)) := by
    intro cap
    obtain ⟨w,hw,hh⟩ := Load.density σ (S := S) (by omega) ha cap
    obtain ⟨c,hc,_,x,hx,hz,hf⟩ := h.2 w hw
    exact hf.not_ge (hh x hx ⟨c,hc,hz⟩)
  push Not at fail
  obtain ⟨T,ht,hd⟩ := fail
  rw [Load.two σ hk] at hd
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
  change _ < (1 + (A : ℝ)) * (inside σ T).card at hd
  have h₁ := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1 + A)
  have h₂ := mul_le_mul_of_nonneg_right hquota
    (by positivity : 0 ≤ (Fintype.card σ.voters : ℝ) * T.card)
  linarith only [hd,h₁,h₂]

/-- A profile-dependent lower bound on the degree exposed at every deletion. -/
def Step (σ : Profile k n) (A d : ℝ) :=
  ∀ S, Bad σ A S → ∃ a ∈ S, d < mass σ S - mass σ (S.erase a)

/-- Record a run, so that counts and radius bounds refer to the same winner. -/
inductive Run (σ : Profile k n) (A : ℝ) : Finset (Fin n) → Fin n → Prop
  | stop {S : Finset (Fin n)} {w : Fin n} : w ∈ S → (∀ c ∈ S, ¬ Edge σ A w c) → Run σ A S w
  | peel {S : Finset (Fin n)} {w a : Fin n} : Bad σ A S → a ∈ S →
      (∀ b ∈ S, mass σ S - mass σ (S.erase b) ≤ mass σ S - mass σ (S.erase a)) →
      Run σ A (S.erase a) w → Run σ A S w

lemma Run.mem (run : Run σ A S w) : w ∈ S := by
  induction run with
  | stop hw _ => exact hw
  | peel _ _ _ _ ih => exact (mem_erase.mp ih).2

theorem select (ha₀ : 1 ≤ A) (σ : Profile k n) (hs : S.Nonempty) :
    ∃ w, Run σ A S w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hb : Bad σ A S
    · obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun v => mass σ S - mass σ (S.erase v)) hs
      have hne : (S.erase a).Nonempty := by
        have hh := size_one ha₀ hb
        rw [← card_pos,card_erase_of_mem ha]; omega
      obtain ⟨w,hh⟩ := ih _ (erase_ssubset ha) hne
      exact ⟨w,.peel hb ha hmax hh⟩
    obtain ⟨w,hw,h⟩ : ∃ w ∈ S, ∀ c ∈ S, ¬ Edge σ A w c := by
      by_contra! e
      exact hb ⟨hs,e⟩
    exact ⟨w,.stop hw h⟩

/-- Subsets of targets of the final winner, including those with distinct witnesses. -/
lemma Run.targets_on (run : Run σ A S w) (hd₀ : 0 ≤ d)
    (peel : ∀ U ⊆ S, Bad σ A U → ∃ a ∈ U, d < mass σ U - mass σ (U.erase a)) :
    ∀ T ⊆ S, (∀ c ∈ T, Edge σ A w c) →
      d * T.card ≤ touch σ S T ∧
      d * (T.card - 1) ≤ touch σ (S.erase w) T := by
  induction run with
  | @stop S w hw h =>
    intro T ht he
    have hem : T = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => h c (ht hc) (he c hc)
    subst T
    simp [touch]; linarith
  | @peel S w a hb ha hmax hrun hh =>
      obtain ⟨b,hb',hd⟩ := peel S (Subset.refl _) hb
      have h₁ := hd.trans_le (hmax b hb')
      have hh := hh (fun U hu => peel U (hu.trans (erase_subset a S)))
      have hw := hrun.mem
      intro T ht he
      by_cases hat : a ∈ T
      · have ht' : T.erase a ⊆ S.erase a := fun c hc =>
          mem_erase.mpr ⟨(mem_erase.mp hc).1,ht (mem_erase.mp hc).2⟩
        have hc := (hh (T.erase a) ht' (fun c hc => he c (mem_erase.mp hc).2)).1
        have hcard : ((T.erase a).card : ℝ) + 1 = T.card := by
          exact_mod_cast card_erase_add_one hat
        have hd' := drop σ S T w
        have hm := hmax w (mem_erase.mp hw).2
        have he' := split_touch σ hat S
        have heq := congrArg (d * ·) hcard
        have ht₀ : d * T.card ≤ touch σ S T := by linarith only [hc,heq,he',h₁]
        refine ⟨ht₀,?_⟩
        linarith only [heq,
          hc,hcard,hd',hm,he']
      · have ht' : T ⊆ S.erase a := fun c hc =>
          mem_erase.mpr ⟨by rintro rfl; contradiction,ht hc⟩
        have h' := hh T ht' he
        have sub : (S.erase a).erase w ⊆ S.erase w := fun c hc =>
          mem_erase.mpr ⟨(mem_erase.mp hc).1,(mem_erase.mp (mem_erase.mp hc).2).2⟩
        have h₁' := mono_touch σ (erase_subset a S) T
        exact ⟨h'.1.trans h₁',h'.2.trans (mono_touch σ sub T)⟩

lemma Run.targets (run : Run σ A S w) (hd₀ : 0 ≤ d) (peel : Step σ A d) :
    ∀ T ⊆ S, (∀ c ∈ T, Edge σ A w c) →
      d * T.card ≤ touch σ S T ∧
      d * (T.card - 1) ≤ touch σ (S.erase w) T := by
  exact run.targets_on hd₀ fun U _ => peel U

def fee (σ : Profile k n) (w : Fin n) (L : ℝ) (Z : Finset (Fin n)) :=
  costAt σ w L (fun i => (missing σ i ∩ Z).Nonempty)

lemma fee_lt (hl : 1 ≤ L) (hw : High σ L w) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {Z : Finset (Fin n)} (hz : ∀ c ∈ Z, x c = 0)
    (hf : ENNReal.ofReal (1 + 2 * L) < Biased.value σ x w) :
    share σ (fee σ w L Z) < 1 := by
  apply event_lt hl hw hx hf
  rintro i ⟨b,hb⟩
  obtain ⟨hi,hz'⟩ := mem_inter.mp hb
  have hn : b ∉ listed σ.report i := mem_compl.mp hi
  refine ⟨b,hz b hz',?_,fun _ => hn⟩
  intro hi'
  obtain ⟨j,_,he⟩ := mem_map.mp hi'
  exact he ▸ above_of_missing j hn

omit [NeZero n] in
/-- Charge omitted low-coverage zeros separately on ballots not internal to H. -/
lemma fee_ge (hl : 1 ≤ L) (hk : k + 2 = n) {H Z : Finset (Fin n)} (hw : w ∉ Z) :
    ((1 + L) / 2) * (∑ a ∈ Z \ H, (1 - cov σ a)) +
      (L * touch σ H (Z ∩ H) + touch σ (H.erase w) (Z ∩ H)) ≤ share σ (fee σ w L Z) := by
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
  unfold fee costAt hit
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
      nlinarith [show ((missing σ i ∩ B).card : ℝ) ≤ 2 by exact_mod_cast hc]
    next hwi =>
      have ht : missing σ i ∩ B ⊆ (missing σ i).erase w := fun a ha =>
        mem_erase.mpr ⟨by rintro rfl; exact hw (mem_inter.mp (sub ha)).2,(mem_inter.mp ha).1⟩
      have hc := card_le_card ht
      rw [card_erase_of_mem (show w ∈ missing σ i from mem_compl.mpr hwi),missing_card σ hk] at hc
      nlinarith [show ((missing σ i ∩ B).card : ℝ) ≤ 1 by exact_mod_cast (show
        (missing σ i ∩ B).card ≤ 1 by omega)]
  have he : missing σ i ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun a ha => hh ⟨a,sub ha⟩)
  simp [he,hh]

open Classical in
def highSet (σ : Profile k n) (A : ℝ) := univ.filter (High σ A)

lemma eligible (hk : k + 2 = n) (hn : 4 ≤ n) (ha : 1 ≤ A) (σ : Profile k n) :
    (highSet σ A).Nonempty := by
  classical
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have hc : ∑ a, cov σ a = (k : ℝ) := by
    change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hp.ne']
  unfold highSet
  by_contra he
  have hh (a : Fin n) (_ : a ∈ univ) : cov σ a < 0.5 := by
    by_contra! h
    exact he ⟨a,mem_filter.mpr ⟨mem_univ _,show High σ A a by unfold High; nlinarith⟩⟩
  have hs := sum_lt_sum_of_nonempty univ_nonempty hh
  rw [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith [show (k : ℝ) + 2 = n by exact_mod_cast hk,show (4 : ℝ) ≤ n by exact_mod_cast hn]

/-- Count the high and low zero coordinates separately. A and d precede w.
L, the zero set, and the witness are all quantified after w. -/
theorem budget (hk : k + 2 = n) (ha : 1 ≤ A) (hd : 0 ≤ d)
    (hstep : Step σ A d)
    (run : Run σ A (highSet σ A) w) :
    ∀ L : ℝ, A ≤ L → ∀ Z : Finset (Fin n), ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, x a = 0) → ENNReal.ofReal (1 + 2 * L) < Biased.value σ x w →
      let H := highSet σ A
      ((1 + L) / 2) * (∑ a ∈ Z \ H, (1 - cov σ a)) +
        d * ((1 + L) * (Z ∩ H).card - 1) < 1 := by
  classical
  let H := highSet σ A
  have h := run.targets hd hstep
  have hw : w ∈ univ.filter (High σ A) := run.mem
  have hi : High σ A w := (mem_filter.mp hw).2
  intro L hl Z x hx hz hf
  have hl' := ha.trans hl
  have hi' : High σ L w := hi.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl hl) (Paths.cover_pos σ w))
  have hf' : ENNReal.ofReal (1 + 2 * A) < Biased.value σ x w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hf
  have he (c) (hc : c ∈ Z) : Edge σ A w c := ⟨hi,x,hx,hz c hc,hf'⟩
  have hw' : w ∉ Z := fun hh => edge_ne ha (he w hh) rfl
  have h₁ := h (Z ∩ H) inter_subset_right (fun c hc => he c (mem_inter.mp hc).1)
  have h₂ := (fee_ge (H := H) hl' hk hw').trans_lt (fee_lt hl' hi' hx hz hf)
  apply lt_of_le_of_lt _ h₂
  apply add_le_add le_rfl
  linarith only [mul_le_mul_of_nonneg_left h₁.1 (by linarith : 0 ≤ L),h₁.2]

/-- The same winner serves every L and every size satisfying the joint budget. -/
theorem safe (hk : k + 2 = n) (ha : 1 ≤ A) (hd : 0 ≤ d)
    (hcap : 2 * (1 + A) * d ≤ A) (hstep : Step σ A d)
    (run : Run σ A (highSet σ A) w) :
    ∀ L : ℝ, A ≤ L → ∀ Z : Finset (Fin n),
      1 ≤ d * ((1 + L) * Z.card - 1) →
      ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∀ a ∈ Z, x a = 0) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  have hw := budget hk ha hd hstep run
  intro L hl Z hZ x hx hz
  by_contra! hf
  let H := highSet σ A
  have hh := hw L hl Z x hx hz hf
  have hc : ∑ _a ∈ Z \ H, 2 * d ≤ ∑ a ∈ Z \ H, (1 - cov σ a) := by
    apply sum_le_sum
    intro a h
    have he : ¬ High σ A a := by
      have hn := (mem_sdiff.mp h).2
      simpa [H,highSet] using hn
    unfold High at he
    apply le_of_mul_le_mul_left _ (show 0 < 1 + A by linarith)
    linarith
  rw [sum_const,nsmul_eq_mul] at hc
  have he : ((Z \ H).card : ℝ) + (Z ∩ H).card = Z.card := by
    exact_mod_cast card_sdiff_add_card_inter Z H
  have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (1 + L) / 2 by linarith)
  rw [← he] at hZ
  dsimp only [H] at hZ h₁
  linarith only [hh,hZ,h₁]

/-- Lift a common-zero guarantee to a whole region of small coordinates. -/
theorem lift (hl : 1 ≤ L) {Z : Finset (Fin n)}
    (h : ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∀ a ∈ Z, x a = 0) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L)) :
    ∃ p, Joint.Price σ L w p ∧ Joint.Supported Z p ∧ (∀ a, 0 ≤ p a) ∧
    ∀ B : ℝ, L ≤ B → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (1 + B) * (∑ i, p i * x i) ≤ (B - L) * x w →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  obtain ⟨p,hp,hs,hpos⟩ := (Joint.common_zero (by linarith : 0 ≤ L)).mp h
  refine ⟨p,hp,hs,hpos,fun B hb x hx hh => ?_⟩
  have h₁ := (mul_le_mul_of_nonneg_left (hp.2 x) (by linarith : 0 ≤ 1 + B)).trans hh
  have h₂ : x w ≤ share σ (fun i => suffix (σ.report i) x w) +
      share σ (fun i => inversion (σ.report i) x) := by
    rw [← avg_add]
    refine (avg_const (σ := σ) (x w)).ge.trans ?_
    apply TwoOmissions.mono
    intro i
    exact sub_le_iff_le_add'.mp (suffix_gap (σ.report i))
  apply (Joint.test (by linarith) hx).mpr
  rw [Joint.margin,avg_sub,avg_mul] at h₁ ⊢
  apply le_of_mul_le_mul_left _ (show 0 < 1 + L by linarith)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hb)]

theorem near (hk : k + 2 = n) (ha : 1 ≤ A) (hd : 0 ≤ d)
    (hcap : 2 * (1 + A) * d ≤ A) (hstep : Step σ A d)
    (run : Run σ A (highSet σ A) w) :
    ∀ L : ℝ, A ≤ L → ∀ Z : Finset (Fin n),
      1 ≤ d * ((1 + L) * Z.card - 1) →
      ∀ B : ℝ, L ≤ B → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, (1 + B) * x a ≤ (B - L) * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  have hw := safe hk ha hd hcap hstep run
  intro L hl Z hz B hb x hx hh
  obtain ⟨p,hp,hs,hpos,h⟩ := lift (ha.trans hl) (hw L hl Z hz)
  apply h B hb x hx
  rw [mul_sum]
  calc
    _ ≤ ∑ i, p i * ((B - L) * x w) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ Z
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hh i hi) (hpos i)
      simp [hs i hi]
    _ = _ := by rw [← sum_mul,hp.1,one_mul]

/-- Exact solution of the scalar sufficient inequality for a prescribed count r. -/
def threshold (r : ℕ) : ℝ :=
  (3 + Real.sqrt (16 * (r : ℝ)^2 - 8 * r + 9)) / (4 * r)

lemma threshold_spec {r : ℕ} (hr : 2 ≤ r) :
    1 ≤ threshold r ∧ threshold r ≤ 4 / 3 ∧
    2 * (r : ℝ) * threshold r ^ 2 - 3 * threshold r + 1 - 2 * r = 0 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let u := Real.sqrt (16 * (r : ℝ)^2 - 8 * r + 9)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : u^2 = 16 * (r : ℝ)^2 - 8 * r + 9 := Real.sq_sqrt (by nlinarith)
  have h₀ : 0 < (4 : ℝ) * r := by linarith
  have ht : threshold r * (4 * r) = 3 + u := div_mul_cancel₀ _ h₀.ne'
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ h₀
    rw [ht]
    by_contra! hh
    nlinarith [mul_pos (show 0 < 4 * (r : ℝ) - 3 - u by linarith)
      (show 0 < 4 * (r : ℝ) - 3 + u by linarith)]
  · apply le_of_mul_le_mul_right _ h₀
    rw [ht]
    by_contra! hh
    have h₁ : (16 / 3 : ℝ) * r - 3 < u := by linarith
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < u + ((16 / 3 : ℝ) * r - 3) by linarith),
      mul_le_mul_of_nonneg_left hr' (show 0 ≤ (r : ℝ) by positivity)]
  · apply mul_left_cancel₀ (show (8 : ℝ) * r ≠ 0 by linarith)
    have he := congrArg (· ^ 2) (show threshold r * (4 * r) - 3 = u by linarith)
    linarith only [he,hs]

/-- One choice before any radii. In particular, L can rise above A
as the number of coordinates decreases. -/
theorem family (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n)
    (ha : 1 ≤ A) (hu : A ≤ 4 / 3) :
    ∃ w, ∀ L : ℝ, A ≤ L → ∀ Z : Finset (Fin n),
      1 + A ≤ 2 * (A - 1) * ((1 + L) * Z.card - 1) →
      ∀ B : ℝ, L ≤ B → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, (1 + B) * x a ≤ (B - L) * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  let d := 2 * (A - 1) / (1 + A)
  have he : (1 + A) * d = 2 * (A - 1) := mul_div_cancel₀ _ (by linarith)
  have hd : 0 ≤ d := div_nonneg (by linarith) (by linarith)
  have hs : Step σ A d := fun _ h => dense_step hk ha he.le h
  obtain ⟨w,run⟩ := select ha σ (eligible hk hn ha σ)
  have hw := near hk ha hd (by linarith) hs run
  refine ⟨w,fun L hl Z hz => hw L hl Z ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 1 + A by linarith)
  rwa [← mul_assoc,he,mul_one]

/-- All target radii can independently vary over a common relative interval.
The winner depends on r but not on t, Z, or x. -/
theorem ranked (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n) {r : ℕ} (hr : 2 ≤ r) :
    ∃ w, ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ Z : Finset (Fin n), r ≤ Z.card →
      ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∀ a ∈ Z, x a ≤ t * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal ((1 + 2 * threshold r + t) / (1 - t)) := by
  obtain ⟨ha,hu,hq⟩ := threshold_spec hr
  obtain ⟨w,hw⟩ := family hk hn σ ha hu
  refine ⟨w,fun t ht ht' Z hz x hx h => ?_⟩
  let A := threshold r
  let B := (A + t) / (1 - t)
  have hp : 0 < 1 - t := by linarith
  have he : B * (1 - t) = A + t := div_mul_cancel₀ _ hp.ne'
  have hA : 1 ≤ A := ha
  have hb : A ≤ B := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith
  have hn' : 1 + A ≤ 2 * (A - 1) * ((1 + A) * Z.card - 1) := by
    have hs : (r : ℝ) ≤ Z.card := by exact_mod_cast hz
    have he' : 1 + A = 2 * (A - 1) * ((1 + A) * r - 1) := by unfold A; linarith
    refine he'.le.trans ?_
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 + A)) le_rfl)
      (by linarith)
  have hv : (1 + 2 * threshold r + t) / (1 - t) = 1 + 2 * B := by
    apply (div_eq_iff hp.ne').mpr
    change 1 + 2 * A + t = _
    linarith
  rw [hv]
  apply hw A le_rfl Z hn' B hb x hx
  intro a ha'
  refine (mul_le_mul_of_nonneg_left (h a ha') (by linarith : 0 ≤ 1 + B)).trans ?_
  rw [← mul_assoc,show (1 + B) * t = B - A by linarith]

end TopKVoting.Pairs
