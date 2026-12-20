module

public import LeanSmallProblems.TopKVoting.Many

/-! # Charging only those pairs that remain in the candidate set -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Block
open Paper Polar Linear Biased TwoOmissions Cycles Cut Pairs
open Load (missing missing_card)

variable {k n : ℕ} {σ : Profile k n} {S : Finset (Fin n)} {w c : Fin n} {L : ℝ}

/-- Two different missing labels in S exhaust the omission set. -/
lemma internal (hk : k + 2 = n) {i : σ.voters} (hw : w ∈ S)
    (hc : c ∈ S) (h : w ≠ c) (ha : w ∈ missing σ i) (hb : c ∈ missing σ i) :
    missing σ i ⊆ S := by
  have he : ({w,c} : Finset (Fin n)) = missing σ i := by
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    simp [missing_card σ hk,h]
  rw [← he]
  exact insert_subset hw (singleton_subset_iff.mpr hc)

/-- The same ticket pairing bounds arbitrary later choices of payments.
Only omissions internal to S can generate loss. -/
lemma local_ticket (hk : k + 2 = n) (hw : w ∈ S) (ht : Mirror.Ticket σ S w)
    (x : Fin n → ℝ) (D Z : σ.voters → ℝ) (a : ℝ) (U : σ.voters → ℝ)
    (hu : ∀ i, 0 ≤ U i)
    (hz : ∀ i b, b ∈ S → (b = w ∨ Above (σ.report i) w b) → Z i ≤ x b)
    (hm : ∀ i j b, b ∈ S → w ∈ missing σ i → b ∈ missing σ i →
      x b ≤ D j → Z i ≤ D j + (a + U i))
    (hf : ∀ j, ∃ c ∈ S, ∀ b ∈ S, (b = c ∨ Above (σ.report j) b c) → x b ≤ D j) :
    2 * (share σ Z - share σ D) ≤
      a * (mass σ S - mass σ (S.erase w)) + share σ U := by
  classical
  let G (i : σ.voters) := if missing σ i ⊆ S then a + U i else 0
  have hh : ∀ i j b, b ∈ S → w ∈ missing σ i → b ∈ missing σ i →
      x b ≤ D j → Z i ≤ D j + G i := by
    intro i j b hb hi hj he
    unfold G
    split
    · exact hm i j b hb hi hj he
    next hn =>
      have eq := of_not_not (fun h => hn (internal hk hw hb h hi hj))
      rw [add_zero]
      exact (hz i b hb (Or.inl eq.symm)).trans he
  apply (ht x D Z G hz hh hf).trans
  rw [loss,← avg_mul,← avg_add]
  apply TwoOmissions.mono
  intro i
  by_cases h : w ∈ listed σ.report i
  · simp [hit,h,Load.missing,hu]
  have hm' : w ∈ missing σ i := mem_compl.mpr h
  simp [G,hit,h,hm']
  split_ifs <;> simp [hu]

/-- On a ballot missing w, at least one copy must receive w itself.
Outside the induced omission graph both copies must receive w. -/
lemma support (hk : k + 2 = n) (hw : w ∈ S) (ht : Mirror.Ticket σ S w)
    (hc : c ∈ S) (hne : w ≠ c) :
    2 * (1 - cov σ w - Paths.h σ w c) ≤ mass σ S - mass σ (S.erase w) := by
  classical
  have h := local_ticket hk hw ht (fun b => if b = w then 1 else 0)
    (Paths.cmp σ w c) (fun i => 1 - hit (listed σ.report) w i) 1 (fun _ => 0)
    (by simp) (by
      intro i b _ hb
      rcases hb with rfl|hb
      · unfold hit; split <;> simp
      simp [hit,above_mem hb]; split <;> norm_num)
    (by
      intro i j b _ _ _ _
      unfold hit Paths.cmp
      split_ifs <;> norm_num) (by
      intro j
      refine ⟨c,hc,fun b _ hb => ?_⟩
      by_cases h : b = w
      · subst b
        simp [Paths.cmp,hb.resolve_left hne]
      simp [h,Paths.cmp]; split <;> norm_num)
  rw [avg_sub,avg_const,avg_const,one_mul,add_zero] at h
  exact h

variable [NeZero n]

/-- A numerical certificate. The two sides of the coverage constraint
meet at A = X / 2, so the two linear branches suffice. -/
def Cert (L d t₀ : ℝ) : Prop :=
  ∀ X A U D Z : ℝ, 0 ≤ X → 0 ≤ A → A ≤ X → 0 ≤ U →
    L * D < Z → X + U ≤ D + Z →
    2 * (Z - D) ≤ d * X → 2 * (Z - D) ≤ d * A + U →
    t₀ * A ≤ X - Z →
    (X ≤ 2 * A → t₀ * A + (1 - t₀ - d / 2) * (X - A) ≤ X - Z) → False

lemma pair_cert : Cert (9 / 7) 0.28 0.44 := by
  intro X A U D Z _ _ _ hu hf hg h₁ h₂ _ h
  have ha : X ≤ 2 * A := by linarith
  linarith [h ha]

/-- Keep the same ticket, winner and attack available for additional bounds. -/
lemma account_for (hk : k + 2 = n) (hw : w ∈ S) (ht : Mirror.Ticket σ S w)
    (hc : c ∈ S) (hne : w ≠ c) (v : Witness σ L w c) :
    let X := v.x w
    let A := X - v.M
    let D i := inversion (σ.report i) v.x
    let Z i := suffix (σ.report i) v.x w
    let U i := (1 - hit (listed σ.report) w i) * D i
    let m := mass σ S - mass σ (S.erase w)
    0 ≤ X ∧ 0 ≤ A ∧ A ≤ X ∧ 0 ≤ share σ U ∧
    L * share σ D < share σ Z ∧ X + share σ U ≤ share σ D + share σ Z ∧
    2 * (share σ Z - share σ D) ≤ m * X ∧
    2 * (share σ Z - share σ D) ≤ m * A + share σ U ∧
    A * cov σ w + (X - A) * Paths.h σ w c ≤ X - share σ Z ∧
    2 * (1 - cov σ w - Paths.h σ w c) ≤ m := by
  classical
  let X := v.x w
  let A := X - v.M
  let D (i) := inversion (σ.report i) v.x
  let Z (i) := suffix (σ.report i) v.x w
  let U (i) := (1 - hit (listed σ.report) w i) * D i
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have hx : 0 ≤ X := v.pos _
  have hu (i) : 0 ≤ U i := by
    unfold U hit
    split
    · simp
    simpa using (show 0 ≤ D i from le_max_left _ _)
  have hz (i) : Z i ≤ X := suffix_le (Or.inl rfl)
  have hf : L * share σ D < share σ Z := by
    have hh := v.loss
    rw [avg_add,avg_sub,avg_const,avg_mul] at hh
    unfold D Z
    linarith
  have hg : X + share σ U ≤ share σ D + share σ Z := by
    rw [← avg_add,← avg_const (σ := σ) X,← avg_add]
    apply TwoOmissions.mono
    intro i
    unfold U hit
    split
    · simpa [D,Z,X,add_comm] using
        (sub_le_iff_le_add.mp (suffix_gap (σ.report i) (x := v.x) (w := w)))
    next hi =>
      have he : X ≤ Z i := by
        apply le_inf'
        intro b hb
        rcases (mem_filter.mp hb).2 with hh|hh
        · exact le_of_eq (congrArg v.x hh)
        · exact (hi (above_mem hh)).elim
      linarith
  have top (j) : ∃ a ∈ S, ∀ b ∈ S,
      (b = a ∨ Above (σ.report j) b a) → v.x b ≤ D j := by
    refine ⟨c,hc,fun b _ hb => ?_⟩
    rcases hb with he|he
    · rw [he,v.zero]; exact le_max_left _ _
    have h' := inversion_ge (x := v.x) he
    rwa [v.zero,sub_zero] at h'
  have h₁ := local_ticket hk hw ht v.x D Z X (fun _ => 0) (by simp)
    (fun _ _ _ h => suffix_le (h.imp_left Eq.symm))
    (fun i j _ _ _ _ _ => by
      have hd : 0 ≤ D j := le_max_left _ _
      linarith [hz i]) top
  rw [avg_const,add_zero] at h₁
  have h₂ := local_ticket hk hw ht v.x D Z A U hu
    (fun _ _ _ h => suffix_le (h.imp_left Eq.symm)) (by
      intro i j b _ hi hb hh
      have he : v.M - v.x b ≤ D i := v.pay i b (mem_compl.mp hb)
      rw [show U i = D i by simp [U,hit,mem_compl.mp hi]]
      unfold A
      linarith [hz i]) top
  have hh : A * cov σ w + v.M * Paths.h σ w c ≤ X - share σ Z := by
    rw [cov,Paths.h,← avg_mul,← avg_mul,← avg_add,
      ← avg_const (σ := σ) X,← avg_sub]
    apply TwoOmissions.mono
    intro i
    unfold Paths.cmp
    split
    next hi =>
      have he : Z i ≤ 0 := (suffix_le (x := v.x) (Or.inr hi)).trans_eq v.zero
      rw [hit,ite_eq_left (above_mem hi)]
      unfold A
      linarith
    next =>
      unfold hit A
      split
      next hi => linarith [show Z i ≤ v.M from v.cap i hi]
      linarith [hz i]
  have hm' := support hk hw ht hc hne
  refine ⟨hx,ha,
    sub_le_self _ v.nonneg,div_nonneg (sum_nonneg fun i _ => hu i) (by positivity),
    hf,hg,by linarith only [h₁],by linarith only [h₂],?_,hm'⟩
  rwa [show X - A = v.M by unfold A; ring]

/-- Keep the realized coverage and internal omission mass together
before applying any uniform cutoffs. -/
lemma account (hk : k + 2 = n) (hl : 1 ≤ L) (h : Bad σ L S) :
    ∃ w ∈ S, ∃ X A U D Z : ℝ, ∃ c ∈ S,
    let m := mass σ S - mass σ (S.erase w)
    0 ≤ X ∧ 0 ≤ A ∧ A ≤ X ∧ 0 ≤ U ∧ L * D < Z ∧ X + U ≤ D + Z ∧
    2 * (Z - D) ≤ m * X ∧ 2 * (Z - D) ≤ m * A + U ∧
    A * cov σ w + (X - A) * Paths.h σ w c ≤ X - Z ∧
    2 * (1 - cov σ w - Paths.h σ w c) ≤ m := by
  classical
  obtain ⟨w,hw,ht⟩ := Mirror.ticket σ hk (size_one hl h)
  obtain ⟨c,hc,e⟩ := h.2 w hw
  obtain ⟨v⟩ := witness_nonneg (by linarith) e
  exact ⟨w,hw,v.x w,v.x w - v.M,_,_,_,c,hc,account_for hk hw ht hc (edge_ne hl e) v⟩

lemma peel (hk : k + 2 = n) (hl : 1 ≤ L) {d t₀ : ℝ} (cert : Cert L d t₀)
    (hs : ∀ a ∈ S, t₀ ≤ cov σ a) (h : Bad σ L S) :
    ∃ a ∈ S, d < mass σ S - mass σ (S.erase a) := by
  obtain ⟨w,hw,X,A,U,D,Z,c,_,hx,ha,hax,hu,hf,hg,h₁,h₂,hh,hm'⟩ := account hk hl h
  refine ⟨w,hw,?_⟩
  by_contra! hm
  refine cert X A U D Z hx ha hax hu
    hf hg (h₁.trans (by nlinarith only [mul_le_mul_of_nonneg_left hm hx]))
    (h₂.trans (by linarith only [mul_le_mul_of_nonneg_left hm ha])) ?_ ?_
  · have hp : 0 ≤ Paths.h σ w c := by
      apply div_nonneg _ (by positivity)
      apply sum_nonneg
      intro i _
      unfold Paths.cmp; split <;> norm_num
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hax) hp,mul_le_mul_of_nonneg_left (hs w hw) ha]
  intro he
  have he' : X - A ≤ A := by linarith
  have hq : 1 - cov σ w - d / 2 ≤ Paths.h σ w c := by linarith only [hm,hm']
  linarith only [hh,mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hax),
    mul_le_mul_of_nonneg_left (hs w hw) (sub_nonneg.mpr he')]

/-- For an interval of parameters the degree can equal the full increment d. -/
lemma small_cert {d : ℝ} (hd : 0 < d) (hu : d ≤ 1 / 4) :
    Cert (1 + d) d (1 - 2 * d) := by
  intro X A U D Z hx _ _ hU hf hg he ha _ hb
  have loss' : 2 * d * (X + U) < (2 + d) * (2 * (Z - D)) := by
    linarith only [hf,mul_le_mul_of_nonneg_left hg hd.le]
  have gap : 0 < d * X / 2 - U := by
    apply pos_of_mul_pos_right _ hd.le
    linarith only [loss',mul_le_mul_of_nonneg_left he (show 0 ≤ 2 + d by linarith)]
  have shift : d * X / 2 - U ≤ A - X / 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < d * (2 + d) by positivity)
    have hh : d * (2 + d) ≤ 2 - d := by nlinarith
    linarith only [loss',mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 + d by linarith),
      mul_le_mul_of_nonneg_right hh gap.le]
  have basic : X / 2 - (3 / 16) * d * X - U / 8 ≤ X - Z := by
    have hh : 1 / 8 ≤ 1 - 7 / 2 * d := by linarith
    linarith only [hb (by linarith),shift,
      mul_le_mul_of_nonneg_right hh (gap.le.trans shift)]
  have hh : 1 ≤ (2 + d) * (1 / 2 - 3 / 16 * d) := by nlinarith
  linarith only [hf,mul_le_mul_of_nonneg_left basic (show 0 ≤ 2 + d by linarith),
    mul_le_mul_of_nonneg_right hh hx, mul_le_mul_of_nonneg_left hg
      (show 0 ≤ 1 + d by linarith),hU,mul_nonneg hd.le hU]

/-- If the preferred coverage cutoff is unattainable, a single high candidate
suffices. Everybody else then has enough omissions to pay directly. -/
lemma pool (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n)
    (hl : 1 ≤ L) {d : ℝ} (ht : 1 ≤ (1 + L) * (1 - 2 * d)) (cert : Cert L d (1 - 2 * d)) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ a ∈ S, High σ L a) ∧
      (∀ a ∉ S, 2 * d < 1 - cov σ a) ∧
      ∀ U ⊆ S, Bad σ L U → ∃ a ∈ U, d < mass σ U - mass σ (U.erase a) := by
  classical
  let H := univ.filter fun a => 1 - 2 * d ≤ cov σ a
  have hi (a) (ha : a ∈ H) : 1 - 2 * d ≤ cov σ a := (mem_filter.mp ha).2
  have ho (a) (ha : a ∉ H) : 2 * d < 1 - cov σ a := by
    have h : ¬ 1 - 2 * d ≤ cov σ a := fun t => ha (mem_filter.mpr ⟨mem_univ _,t⟩)
    linarith
  by_cases h : H.Nonempty
  · refine ⟨H,h,fun a ha => ht.trans (mul_le_mul_of_nonneg_left (hi a ha)
      (by linarith)),ho,fun U hu => peel hk hl cert (fun a ha => hi a (hu ha))⟩
  obtain ⟨w,hw⟩ := eligible hk hn hl σ
  have he : High σ L w := (mem_filter.mp hw).2
  refine ⟨{w},singleton_nonempty _,by simpa using he,
    fun a _ => ho a (fun ha => h ⟨a,ha⟩),?_⟩
  intro U hu hb
  have ht' := card_le_card hu
  rw [card_singleton] at ht'
  have hb' := size_one hl hb
  omega

lemma strict_mass {d : ℝ} (hd : 0 ≤ d) (run : Run σ L S w)
    (step : ∀ U ⊆ S, Bad σ L U → ∃ a ∈ U, d < mass σ U - mass σ (U.erase a))
    (T : Finset (Fin n)) (ht : T ⊆ S) (he : ∀ c ∈ T, Edge σ L w c)
    (hne : T.Nonempty) : d * T.card < mass σ S := by
  cases run with
  | stop _ h =>
    obtain ⟨c,hc⟩ := hne
    exact (h c (ht hc) (he c hc)).elim
  | @peel S w a hb _ hm r =>
    obtain ⟨b,hb',hl⟩ := step S (Subset.refl _) hb
    have h₁ := hl.trans_le (hm b hb')
    have h₂ := (r.targets_on hd (fun U hu => step U (hu.trans (erase_subset _ _)))
      (T.erase a) (erase_subset_erase a ht) fun c hc => he c (mem_erase.mp hc).2).1
    unfold Triple.touch at h₂
    have hc : (T.card : ℝ) ≤ (T.erase a).card + (1 : ℝ) := by
      by_cases h : a ∈ T
      · exact_mod_cast (card_erase_add_one h).symm.le
      simp [erase_eq_of_notMem h]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hc hd,
      mass_pos σ ((S.erase a) \ T.erase a)]

omit [NeZero n] in
lemma outside (hk : k + 2 = n) (σ : Profile k n) (S : Finset (Fin n)) :
    ∑ w ∈ Sᶜ, (1 - cov σ w) ≤ 2 * (1 - mass σ S) := by
  rw [mass_avg,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
  simp_rw [cov,← avg_sub]
  unfold share
  rw [← sum_div,sum_comm (s := Sᶜ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  have eq : ∑ w ∈ Sᶜ, (1 - hit (listed σ.report) w i) =
      ((Sᶜ ∩ missing σ i).card : ℝ) := by
    rw [← filter_mem_eq_inter,← sum_boole]
    apply sum_congr rfl
    intro w _
    by_cases he : w ∈ listed σ.report i <;> simp [he,hit,Load.missing]
  rw [eq]
  split
  next h =>
    have he : Sᶜ ∩ missing σ i = ∅ := by
      ext a
      simp only [mem_inter,mem_compl,notMem_empty,iff_false]
      exact fun ha => ha.1 (h ha.2)
    simp [he]
  next =>
    have he := card_le_card (inter_subset_right (s₁ := Sᶜ) (s₂ := missing σ i))
    rw [missing_card σ hk] at he
    norm_num
    exact_mod_cast he

lemma exceptions (hk : k + 2 = n) {d : ℝ} (hd : 0 ≤ d)
    (ho : ∀ a ∉ S, 2 * d < 1 - cov σ a) (run : Run σ L S w)
    (step : ∀ U ⊆ S, Bad σ L U → ∃ a ∈ U, d < mass σ U - mass σ (U.erase a))
    (F : Finset (Fin n)) (he : ∀ c ∈ F, Edge σ L w c) : d * F.card < 1 := by
  classical
  have hl : d * (Sᶜ.card : ℝ) ≤ 1 - mass σ S := by
    have h := (sum_le_sum (s := Sᶜ) (fun a ha => (ho a (mem_compl.mp ha)).le)).trans
      (outside hk σ S)
    rw [sum_const,nsmul_eq_mul] at h
    linarith
  have hc : (F.card : ℝ) ≤ Sᶜ.card + ((F ∩ S).card : ℝ) := by
    have h : F \ S ⊆ Sᶜ := fun _ ha => mem_compl.mpr (mem_sdiff.mp ha).2
    exact_mod_cast (card_sdiff_add_card_inter F S).symm.le.trans
      (Nat.add_le_add_right (card_le_card h) _)
  by_cases h : (F ∩ S).Nonempty
  · have hs := strict_mass hd run step (F ∩ S) inter_subset_right
      (fun c h' => he c (mem_inter.mp h').1) h
    linarith only [hs,hl,mul_le_mul_of_nonneg_left hc hd]
  have ht : (F ∩ S).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  rw [ht,Nat.cast_zero,add_zero] at hc
  by_cases hx : Sᶜ.Nonempty
  · have hh := (sum_lt_sum_of_nonempty hx (fun a ha => ho a (mem_compl.mp ha))).trans_le
      (outside hk σ S)
    rw [sum_const,nsmul_eq_mul] at hh
    linarith only [mass_pos σ S,hh,mul_le_mul_of_nonneg_left hc hd]
  rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero] at hc
  linarith only [mul_le_mul_of_nonneg_left hc hd]

/-- One winner is chosen before the core, the radii, and any relaxation B. -/
theorem family (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n)
    (hl : 1 ≤ L) {d : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ (1 + L) * (1 - 2 * d))
    (cert : Cert L d (1 - 2 * d)) :
    ∃ F : Finset (Fin n), d * F.card < 1 ∧ ∃ w ∉ F,
      ∀ Z : Finset (Fin n), (¬ Z ⊆ F ∨ 1 ≤ d * ((1 + L) * Z.card - 1)) →
      ∀ B : ℝ, L ≤ B → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, (1 + B) * x a ≤ (B - L) * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  classical
  obtain ⟨S,hs,hi,ho,step⟩ := pool hk hn σ hl ht cert
  obtain ⟨w,run⟩ := Pairs.select hl σ hs
  have hw := hi w run.mem
  let F := univ.filter (Edge σ L w)
  have hF := exceptions hk hd ho run step F (fun _ h => (mem_filter.mp h).2)
  refine ⟨F,hF,w,fun h => edge_ne hl (mem_filter.mp h).2 rfl,fun Z hz => ?_⟩
  have safe : ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∀ a ∈ Z, x a = 0) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L) := by
    intro x hx h₀
    by_contra! hf
    have he (c) (hc : c ∈ Z) : Edge σ L w c := ⟨hw,x,hx,h₀ c hc,hf⟩
    replace hz := hz.resolve_left (not_not.mpr (show Z ⊆ F from fun c hc =>
      mem_filter.mpr ⟨mem_univ _,he c hc⟩))
    have hw' : w ∉ Z := fun hh => edge_ne hl (he w hh) rfl
    have ha := run.targets_on hd step (Z ∩ S) inter_subset_right
      (fun c hc => he c (mem_inter.mp hc).1)
    have hb := (fee_ge (H := S) hl hk hw').trans_lt (fee_lt hl hw hx h₀ hf)
    have hc : ∑ _a ∈ Z \ S, 2 * d ≤ ∑ a ∈ Z \ S, (1 - cov σ a) :=
      sum_le_sum fun a h => (ho a (mem_sdiff.mp h).2).le
    rw [sum_const,nsmul_eq_mul] at hc
    have eq : ((Z \ S).card : ℝ) + (Z ∩ S).card = Z.card := by
      exact_mod_cast card_sdiff_add_card_inter Z S
    rw [← eq] at hz
    linarith only [hz,hb,ha.2,mul_le_mul_of_nonneg_left ha.1 (show 0 ≤ L by linarith),
      mul_le_mul_of_nonneg_left hc (show 0 ≤ (1 + L) / 2 by linarith)]
  intro B hB x hx hh
  obtain ⟨p,hp,hs',hpos,h⟩ := lift hl safe
  apply h B hB x hx
  rw [mul_sum]
  calc
    _ ≤ ∑ i, p i * ((B - L) * x w) := by
      apply sum_le_sum
      intro i _
      by_cases hi' : i ∈ Z
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hh i hi') (hpos i)
      simp [hs' i hi']
    _ = _ := by rw [← sum_mul,hp.1,one_mul]

/-- The four exceptions and the joint bound now use 1.2 as their common base. -/
theorem common (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n) :
    ∃ F : Finset (Fin n), F.card ≤ 4 ∧ ∃ w ∉ F,
      ∀ Z : Finset (Fin n), (¬ Z ⊆ F ∨ 3 ≤ Z.card) →
      ∀ B : ℝ, 1.2 ≤ B → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, (1 + B) * x a ≤ (B - 1.2) * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  have he := small_cert (d := 0.2) (by norm_num) (by norm_num)
  norm_num at he
  obtain ⟨F,hF,w,hw,hh⟩ := family hk hn σ (L := 1.2) (d := 0.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact he)
  have hf : F.card < 5 := by exact_mod_cast (show (F.card : ℝ) < 5 by linarith)
  refine ⟨F,by omega,w,hw,fun Z hz => hh Z (hz.imp_right fun h => ?_)⟩
  linarith [show (3 : ℝ) ≤ Z.card by exact_mod_cast h]

variable {r : ℕ}

/-- The increment above 1, with a separate choice for pairs. -/
def inc (r : ℕ) : ℝ :=
  if r = 2 then 2 / 7 else (1 + Real.sqrt (4 * (r : ℝ) ^ 2 + 1)) / (2 * r) - 1

lemma inc_spec (hr : 3 ≤ r) :
    0 < inc r ∧ inc r ≤ 1 / 4 ∧ inc r * ((2 + inc r) * r - 1) = 1 := by
  let u := Real.sqrt (4 * (r : ℝ) ^ 2 + 1)
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : u ^ 2 = 4 * (r : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hp : 0 < 2 * (r : ℝ) := by linarith
  have he : (inc r + 1) * (2 * r) = 1 + u := by
    rw [inc,ite_eq_right (by omega),sub_add_cancel]
    exact div_mul_cancel₀ _ hp.ne'
  refine ⟨?_,?_,?_⟩
  · have h : 2 * (r : ℝ) ≤ u := by nlinarith
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  · have h : u ≤ 2 * (r : ℝ) + 1 / 2 := by nlinarith
    apply le_of_mul_le_mul_right _ hp
    linarith
  apply mul_left_cancel₀ (show 4 * (r : ℝ) ≠ 0 by linarith)
  have he' := congrArg (· ^ 2) (show (inc r + 1) * (2 * r) - 1 = u by linarith)
  linarith only [he',hs]

lemma params (hr : 2 ≤ r) :
    ∃ d : ℝ, 0 ≤ d ∧ 1 ≤ 1 + inc r ∧ 1 ≤ (1 + (1 + inc r)) * (1 - 2 * d) ∧
    Cert (1 + inc r) d (1 - 2 * d) ∧ 1 ≤ d * ((1 + (1 + inc r)) * r - 1) := by
  by_cases he : r = 2
  · subst r
    refine ⟨0.28,by norm_num,by norm_num [inc],by norm_num [inc],?_,by norm_num [inc]⟩
    convert pair_cert using 1 <;> norm_num [inc]
  obtain ⟨hd,hu,hq⟩ := inc_spec (show 3 ≤ r by omega)
  exact ⟨inc r,hd.le,by linarith,by nlinarith,small_cert hd hu,by linarith⟩

theorem ranked (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n) (hr : 2 ≤ r) :
    ∃ w, ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ Z : Finset (Fin n), r ≤ Z.card →
      ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∀ a ∈ Z, x a ≤ t * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal ((3 + 2 * inc r + t) / (1 - t)) := by
  obtain ⟨d,hd,hl,ht,cert,hq⟩ := params hr
  obtain ⟨_,_,w,_,hw⟩ := family hk hn σ hl hd ht cert
  refine ⟨w,fun t _ ht' Z hz x hx h => ?_⟩
  let B := (1 + inc r + t) / (1 - t)
  have hp : 0 < 1 - t := by linarith
  have he : B * (1 - t) = 1 + inc r + t := div_mul_cancel₀ _ hp.ne'
  have hb : 1 + inc r ≤ B := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith
  have hZ : 1 ≤ d * ((1 + (1 + inc r)) * Z.card - 1) :=
    hq.trans (mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ Z.card by exact_mod_cast hz)
        (by linarith)) le_rfl) hd)
  rw [show (3 + 2 * inc r + t) / (1 - t) = 1 + 2 * B by
    apply (div_eq_iff hp.ne').mpr; linarith]
  apply hw Z (Or.inr hZ) B hb x hx
  intro a ha
  refine (mul_le_mul_of_nonneg_left (h a ha) (by linarith : 0 ≤ 1 + B)).trans ?_
  rw [← mul_assoc,show (1 + B) * t = B - (1 + inc r) by linarith]

theorem upper (hk : k + 2 = n) (hn : 4 ≤ n) (hr : 2 ≤ r) :
    Many.W k n r ≤ ENNReal.ofReal (3 + 2 * inc r) := by
  apply iSup_le
  intro σ
  obtain ⟨w,hw⟩ := ranked hk hn σ hr
  apply iInf_le_of_le w
  refine iSup_le fun Z => iSup_le fun hz => iSup_le fun x =>
    iSup_le fun hx => iSup_le fun hx' => ?_
  simpa using hw 0 le_rfl zero_lt_one Z hz x hx (fun a ha => by simp [hx' a ha])

theorem pair (hk : k + 2 = n) (hn : 4 ≤ n) :
    Many.W k n 2 ≤ ENNReal.ofReal (25 / 7) := by
  have h := upper hk hn (r := 2) le_rfl
  norm_num [inc] at h ⊢
  exact h

theorem many (hk : k + 2 = n) (hn : 4 ≤ n) (hr : 3 ≤ r) :
    Many.W k n r ≤ ENNReal.ofReal (1 + (1 + Real.sqrt (4 * (r : ℝ) ^ 2 + 1)) / r) := by
  refine (upper hk hn (r := r) (by omega)).trans (le_of_eq ?_)
  congr 1
  rw [inc,ite_eq_right (by omega)]
  ring

end TopKVoting.Block
