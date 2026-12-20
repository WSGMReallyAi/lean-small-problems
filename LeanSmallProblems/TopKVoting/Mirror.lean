module

public import LeanSmallProblems.TopKVoting.Load

/-!
# Two copies with opposite last places

The same veto winner is tested against two different payment functions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Mirror
open Paper Polar Linear Biased Cycles TwoOmissions Load

variable {k n : ℕ} (σ : Profile k n)

def flipLast (hk : k + 2 = n) (j : σ.voters × Fin 2) : Option (Fin n) :=
  some (((Fintype.equivFinOfCardEq (by simpa using missing_card σ hk j.1 :
    Fintype.card ↥(missing σ j.1) = 2)).symm j.2).val)

open Classical in
lemma split_charge (hk : k + 2 = n) (w : Fin n) (i : σ.voters) (a : ℝ) :
    (∑ t : Fin 2, if Load.charge σ w (flipLast σ hk) (i,t) then a else 0) =
      (1 - hit (listed σ.report) w i) * a := by
  classical
  let e : ↥(missing σ i) ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by simpa using missing_card σ hk i)
  by_cases h : w ∈ missing σ i
  · let b : ↥(missing σ i) := ⟨w,h⟩
    have hh (t : Fin 2) : Load.charge σ w (flipLast σ hk) (i,t) ↔ t ≠ e b := by
      change w ∈ missing σ i ∧ some (e.symm t).val ≠ some b.val ↔ _
      rw [and_iff_right h,ne_eq,Option.some.injEq,← Subtype.ext_iff,e.symm_apply_eq]
    have hw := mem_compl.mp h
    simp only [hh,hit,hw,ite_false,sub_zero,one_mul]
    rw [Fin.sum_univ_two]
    rcases (show e b = 0 ∨ e b = 1 by omega) with he|he <;> simp [he]
  · have hw : w ∈ listed σ.report i := not_not.mp (fun u => h (mem_compl.mpr u))
    simp [Load.charge,h,hit,hw]

variable [NeZero n]

/-- An inequality for all later choices of the two costs and the allowance
on the charged copy of each omitted ballot. -/
def Ticket (S : Finset (Fin n)) (w : Fin n) : Prop :=
  ∀ (x : Fin n → ℝ) (D Z G : σ.voters → ℝ),
    (∀ i b, b ∈ S → (b = w ∨ Above (σ.report i) w b) → Z i ≤ x b) →
    (∀ i j b, b ∈ S → w ∈ missing σ i → b ∈ missing σ i →
      x b ≤ D j → Z i ≤ D j + G i) →
    (∀ j, ∃ c ∈ S, ∀ b ∈ S, (b = c ∨ Above (σ.report j) b c) → x b ≤ D j) →
    2 * (share σ Z - share σ D) ≤ share σ (fun i => (1 - hit (listed σ.report) w i) * G i)

omit [NeZero n] in
lemma ticket (hk : k + 2 = n) {S : Finset (Fin n)} (hs : 3 ≤ S.card) :
    ∃ w ∈ S, Ticket σ S w := by
  classical
  choose f hf hmin using favorite σ (S := S) (by omega)
  let V := σ.voters × Fin 2
  let last := flipLast σ hk
  obtain ⟨l,_,hv⟩ := veto (priority σ last) (fun j : V => f j.1) univ univ rfl univ_nonempty
  let w := f l.1
  refine ⟨w,hf _,?_⟩
  intro x D Z G hz hm htop
  have hb (j) : x (f j) ≤ D j := by
    obtain ⟨c,hc,h⟩ := htop j
    exact h _ (hf _) (hmin j _ hc)
  have h : ∑ i : V, (Z i.1 - if Load.charge σ w last i then G i.1 else 0) ≤
      ∑ j : V, D j.1 := by
    apply hv
    intro i _ j _ hij
    split
    next hch =>
      have hi := hch.1
      have hj : f j.1 ∈ missing σ i.1 := by
        apply mem_compl.mpr
        intro h'
        have h₁ := (listed_iff _ _).mp h'
        have h₂ : k ≤ rank σ.report i.1 w :=
          not_lt.mp (fun h => mem_compl.mp hi ((listed_iff _ _).mpr h))
        change priority σ last i w ≤ priority σ last i (f j.1) at hij
        unfold priority at hij
        split_ifs at hij <;> omega
      exact sub_le_iff_le_add.mpr (hm _ _ _ (hf _) hi hj (hb _))
    next hu =>
      rw [sub_zero]
      exact (hz _ _ (hf _) ((precedes σ last i hij hu).imp_left Eq.symm)).trans (hb _)
  rw [sum_sub_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hh (i) := split_charge σ hk w i (G i)
  simp only [last,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum] at h
  unfold share
  have hp : (0:ℝ) < Fintype.card σ.voters := by positivity
  field_simp
  linarith

variable {σ} {S : Finset (Fin n)} {w c : Fin n} {L : ℝ}

/-- The cost side of the veto test can be raised by any nonnegative function. -/
lemma compare (v : Witness σ L w c) (hw : Ticket σ S w) (hc : c ∈ S)
    (P G : σ.voters → ℝ) (hp : ∀ i, 0 ≤ P i)
    (h : ∀ i j b, b ∈ missing σ i → v.x b ≤ inversion (σ.report j) v.x + P j →
      v.x w ≤ inversion (σ.report j) v.x + P j + G i) :
    2 * (share σ (fun i => suffix (σ.report i) v.x w) -
      (share σ (fun i => inversion (σ.report i) v.x) + share σ P)) ≤
      share σ (fun i => (1 - hit (listed σ.report) w i) * G i) := by
  rw [← avg_add]
  refine hw v.x _ _ _ (fun _ _ _ h => suffix_le (h.imp_left Eq.symm)) ?_ ?_
  · exact fun i j b _ _ hb hb' => (suffix_le (Or.inl rfl)).trans (h i j b hb hb')
  · intro i
    refine ⟨c,hc,?_⟩
    intro b _ hb
    apply le_add_of_le_of_nonneg _ (hp _)
    rcases hb with he|he
    · rw [he,v.zero]
      exact le_max_left _ _
    · have h' := inversion_ge (x := v.x) he
      rwa [v.zero,sub_zero] at h'

omit [NeZero n] in
lemma arithmetic {X A m D Z U P : ℝ} (hm : 0 ≤ m) (hmax : m ≤ 0.23)
    (hL : 2 * m ≤ (L - 1) * (2 + m)) (ha : 0 ≤ A)
    (hd : 0 ≤ D) (hb : X ≤ D + Z - U)
    (h₁ : 2 * (Z - D) ≤ m * A + U)
    (h₂ : 2 * (Z - D) ≤ m * X - P)
    (h₃ : 2 * (Z - (D + P)) ≤ m * (X - 0.69 * A)) : Z ≤ L * D := by
  have hc : (2 + m) * (Z - D) ≤ 2 * m * D := by
    have hx : X - m * A ≤ 2 * D - (Z - D) := by linarith
    have ht : X - 0.23 * A ≤ X - m * A := by
      linarith [mul_le_mul_of_nonneg_right hmax ha]
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (ht.trans hx) hm]
  apply le_of_mul_le_mul_left _ (show 0 < 2 + m by linarith)
  linarith only [hc,mul_le_mul_of_nonneg_right hL hd]

omit [NeZero n] in
lemma factor {m : ℝ} (hm : 0 ≤ m) (hmax : m ≤ 0.23)
    (hL : 2 * m ≤ (L - 1) * (2 + m)) :
    1.69 ≤ (1 + L) * (1 - m) := by
  apply le_of_mul_le_mul_right _ (show 0 < 2 + m by linarith)
  linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ 1 - m by linarith),
    mul_le_mul_of_nonneg_right hmax hm,hmax]

lemma safe (hw : Ticket σ S w) (hc : c ∈ S)
    (hm : 1 - cov σ w ≤ 0.23) (hl : 1 ≤ L)
    (hL : 2 * (1 - cov σ w) ≤ (L - 1) * (2 + (1 - cov σ w))) :
    ¬ Edge σ L w c := by
  classical
  intro e
  obtain ⟨v⟩ := witness_nonneg (by linarith) e
  let H := hit (listed σ.report) w
  let m := 1 - cov σ w
  let A := v.x w - v.M
  let D (i) := inversion (σ.report i) v.x
  let Z (i) := suffix (σ.report i) v.x w
  let P (i) := max 0 (0.69 * A - D i)
  let U (i) := (1 - H i) * D i
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have hd (i) : 0 ≤ D i := le_max_left _ _
  have hz (i) : Z i ≤ v.x w := suffix_le (Or.inl rfl)
  have hg (i) : v.x w - Z i ≤ D i := suffix_gap _
  have hmiss : share σ (fun i => 1 - H i) = m := by rw [avg_sub,avg_const]; rfl
  have hm0 : 0 ≤ m := by
    rw [← hmiss,← avg_const (σ := σ) 0]
    apply mono
    intro i
    unfold H hit
    split <;> norm_num
  have hbad : L * share σ D < share σ Z := by
    have h := v.loss
    rw [avg_add,avg_sub,avg_const,avg_mul] at h
    unfold D Z
    linarith
  have hpaid (i) (hi : w ∈ listed σ.report i) : A ≤ D i :=
    (sub_le_sub_left (v.cap i hi) _).trans (hg i)
  have hsmall : 0.69 * A ≤ v.M := by
    have hdz : A * cov σ w ≤ share σ D := by
      unfold cov
      rw [← avg_mul]
      apply mono
      intro i
      unfold hit
      split
      next hi => simpa using hpaid i hi
      next => simpa using hd i
    have hzz : share σ Z ≤ v.x w - A * cov σ w := by
      unfold cov
      rw [← avg_mul,← avg_const (σ := σ) (v.x w),← avg_sub]
      apply mono
      intro i
      unfold hit
      split
      next hi => simpa [A,Z] using v.cap i hi
      next => simpa using hz i
    have hf := factor hm0 hm hL
    have hh : 1.69 ≤ (1 + L) * cov σ w := by simpa [m] using hf
    change 0.69 * (v.x w - v.M) ≤ _
    have h := mul_le_mul_of_nonneg_right hh ha
    unfold A at *
    linarith only [h,hzz,hbad,mul_le_mul_of_nonneg_left hdz (by linarith : 0 ≤ L)]
  have hp (i) : 0 ≤ P i := le_max_left _ _
  have hb : v.x w ≤ share σ D + share σ Z - share σ U := by
    rw [← avg_add,← avg_sub,← avg_const (σ := σ) (v.x w)]
    apply mono
    intro i
    unfold U H hit
    split
    · linarith [hg i]
    next hi =>
      have he : v.x w ≤ Z i := by
        apply le_inf'
        intro b hb
        rcases (mem_filter.mp hb).2 with hh|hh
        · exact le_of_eq (congrArg v.x hh)
        · exact (hi (above_mem hh)).elim
      linarith
  have h₁ : 2 * (share σ Z - share σ D) ≤ m * A + share σ U := by
    have h := compare v hw hc (fun _ => 0) (fun i => A + D i) (by simp) (by
      intro i j b hbi hj
      have hc' := v.pay i b (mem_compl.mp hbi)
      unfold D A
      linarith)
    rw [avg_const,add_zero] at h
    apply h.trans
    rw [mul_comm m,← hmiss,← avg_mul,← avg_add]
    apply mono
    intro i
    unfold U H
    exact le_of_eq (by ring)
  have h₂ : 2 * (share σ Z - share σ D) ≤ m * v.x w - share σ P := by
    have h := compare v hw hc (fun _ => 0) (fun i => v.x w - P i) (by simp) (by
      intro i j b hbi hj
      have hc' := v.pay i b (mem_compl.mp hbi)
      have hpb : P i ≤ v.x b := max_le (v.pos b) (by unfold D; linarith)
      linarith)
    rw [avg_const,add_zero] at h
    apply h.trans
    rw [mul_comm m,← hmiss,← avg_mul,← avg_sub]
    apply mono
    intro i
    unfold H hit
    split
    next hi =>
      have he : P i = 0 := max_eq_left (by linarith [hpaid i hi])
      simp [he]
    next => simp
  have h₃ : 2 * (share σ Z - (share σ D + share σ P)) ≤ m * (v.x w - 0.69 * A) := by
    have h := compare v hw hc P (fun _ => v.x w - 0.69 * A) hp (by
      intro i j b hbi hj
      have hpp : 0.69 * A - D j ≤ P j := le_max_right _ _
      unfold D at hpp
      linarith)
    apply h.trans
    rw [mul_comm m,← hmiss,← avg_mul]
    apply mono
    intro i
    unfold H
    exact le_of_eq (mul_comm _ _)
  have hD : 0 ≤ share σ D := div_nonneg (sum_nonneg fun i _ => hd i) (by positivity)
  exact hbad.not_ge (arithmetic hm0 hm hL ha hD hb h₁ h₂ h₃)

/-- A local theorem on an arbitrary set. The coverage assumption is
needed only for the actual veto winner. -/
theorem guarantee (hk : k + 2 = n) (hs : 3 ≤ S.card) (hl : 1 ≤ L)
    (h : ∀ a ∈ S, 1 - cov σ a ≤ 0.23 ∧
      2 * (1 - cov σ a) ≤ (L - 1) * (2 + (1 - cov σ a))) :
    ∃ w ∈ S, Good σ S L w := by
  obtain ⟨w,hw,ht⟩ := ticket σ hk hs
  obtain ⟨hm,hL⟩ := h w hw
  have hhi : High σ L w := by
    unfold High
    nlinarith
  refine ⟨w,hw,?_⟩
  rintro x hx ⟨c,hc,hz⟩
  by_contra! hf
  exact safe ht hc hm hl hL ⟨hhi,x,hx,hz,hf⟩

/-- Any internally failing set has a name with a large omission share,
regardless of how many names are in the set. -/
theorem bottleneck (hk : k + 2 = n) (hs : 3 ≤ S.card)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (bad : ∀ w ∈ S, ∃ c ∈ S, Edge σ L w c) :
    ∃ w ∈ S, (3 - L) * (1 - cov σ w) > 2 * (L - 1) := by
  by_contra! hf
  have h (a) (ha : a ∈ S) : 1 - cov σ a ≤ 0.23 ∧
      2 * (1 - cov σ a) ≤ (L - 1) * (2 + (1 - cov σ a)) := by
    have hb := hf a ha
    constructor
    · by_contra! hn
      linarith [mul_lt_mul_of_pos_left hn (by linarith : 0 < 3 - L)]
    · linarith
  obtain ⟨w,hw,hh⟩ := guarantee hk hs (by linarith : 1 ≤ L) h
  obtain ⟨c,hc,_,x,hx,hz,he⟩ := bad w hw
  exact he.not_ge (hh x hx ⟨c,hc,hz⟩)

theorem global (hk : k + 2 = n) (hn : 3 ≤ n) {m : ℝ} (hm : 0 ≤ m)
    (hmax : m ≤ 0.23) (h : ∀ a, 1 - cov σ a ≤ m) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (3 + 4 * m / (2 + m)) := by
  let l := 1 + 2 * m / (2 + m)
  have hl : 1 ≤ l := by unfold l; simp only [le_add_iff_nonneg_right]; positivity
  have hx (a) (_ha : a ∈ (univ : Finset (Fin n))) : 1 - cov σ a ≤ 0.23 ∧
      2 * (1 - cov σ a) ≤ (l - 1) * (2 + (1 - cov σ a)) := by
    refine ⟨(h a).trans hmax,?_⟩
    unfold l
    rw [add_sub_cancel_left,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 2 + m)]
    linarith [h a]
  obtain ⟨w,_,hw⟩ := guarantee hk (by simpa using hn : 3 ≤ (univ : Finset (Fin n)).card) hl hx
  rw [show 3 + 4 * m / (2 + m) = 1 + 2 * l by unfold l; ring]
  refine ⟨w,iSup_le fun x => iSup_le fun hx => iSup_le ?_⟩
  rintro ⟨a,ha⟩
  exact hw x hx ⟨a,mem_univ _,ha⟩

theorem regular (hk : k + 2 = n) (hn : 9 ≤ n) (reg : Regular σ 2) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (3 + 4 / ((n : ℝ) + 1)) := by
  have hp : (0:ℝ) < Fintype.card σ.voters := by positivity
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have h (w) : 1 - cov σ w ≤ 2 / (n : ℝ) := by
    have eq : 1 - cov σ w =
        (countMiss (missing σ) w : ℝ) / Fintype.card σ.voters := by
      rw [cov,← avg_const (σ := σ) 1,← avg_sub]
      unfold share
      congr 1
      unfold countMiss
      rw [card_filter,Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      unfold hit Load.missing
      by_cases h : w ∈ listed σ.report i <;> simp [h]
    rw [eq,div_le_div_iff₀ hp (by linarith : (0:ℝ) < n),mul_comm]
    exact le_of_eq (by exact_mod_cast reg w)
  have hh : (2:ℝ) / n ≤ 0.23 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    linarith
  have u := global hk (by omega) (by positivity) hh h
  have e : (4:ℝ) * (2 / n) / (2 + 2 / n) = 4 / ((n : ℝ) + 1) := by
    field_simp
  rwa [e] at u

open Classical in
def heavyNames (σ : Profile k n) (L : ℝ) :=
  univ.filter fun a => High σ L a ∧ 2 / 9 < 1 - cov σ a

/-- A feedback vertex set with at most eight names, uniform in n.
The hypothesis on S also allows several cycles or paths feeding into cycles. -/
theorem feedback (hk : k + 2 = n) (hl : 1.2 ≤ L) :
    (heavyNames σ L).card ≤ 8 ∧
      ∀ T : Finset (Fin n), T.Nonempty → (∀ a ∈ T, ∃ b ∈ T, Edge σ L a b) →
        ∃ a ∈ T, a ∈ heavyNames σ L := by
  classical
  constructor
  · let H := heavyNames σ L
    by_contra! hh
    have h9 : 9 ≤ H.card := hh
    have hn : H.Nonempty := card_pos.mp (by omega)
    have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
    have hc : ∑ a, cov σ a = (k : ℝ) := by
      change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
      rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
        mul_comm, mul_div_cancel_right₀ _ hp.ne']
    have he : ∑ a, (1 - cov σ a) = 2 := by
      rw [sum_sub_distrib,hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith [show (k : ℝ) + 2 = n by exact_mod_cast hk]
    have hs : ∑ a ∈ H, (1 - cov σ a) ≤ 2 := by
      rw [← he]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro a _ _
      unfold cov
      rw [← avg_const (σ := σ) 1,← avg_sub,← avg_const (σ := σ) 0]
      apply mono
      intro i
      unfold hit
      split <;> norm_num
    have hb : ∑ _a ∈ H, (2 / 9 : ℝ) < ∑ a ∈ H, (1 - cov σ a) :=
      sum_lt_sum_of_nonempty hn (fun a ha => (mem_filter.mp ha).2.2)
    rw [sum_const,nsmul_eq_mul] at hb
    linarith [show (9:ℝ) ≤ H.card by exact_mod_cast h9]
  · intro T hT bad
    obtain ⟨a,ha⟩ := hT
    obtain ⟨b,hb,e⟩ := bad a ha
    obtain ⟨c,hc,f⟩ := bad b hb
    have hab := Cycles.ne hl e
    have hbc := Cycles.ne hl f
    have hac : a ≠ c := by rintro rfl; exact no_pair hl e f
    have hs : 3 ≤ T.card := by
      have hsub : ({a,b,c} : Finset (Fin n)) ⊆ T := by
        intro u hu
        simp only [mem_insert,mem_singleton] at hu
        rcases hu with rfl|rfl|rfl <;> assumption
      simpa [hab,hac,hbc] using card_le_card hsub
    obtain ⟨w,hw,ht⟩ := ticket σ hk hs
    obtain ⟨d,hd,g⟩ := bad w hw
    refine ⟨w,hw,mem_filter.mpr ⟨mem_univ _,g.1,?_⟩⟩
    by_contra! hm
    apply safe ht hd (by linarith) (by linarith : 1 ≤ L) _ g
    have hn : 0 ≤ 1 - cov σ w := by
      unfold cov
      rw [← avg_const (σ := σ) 1,← avg_sub,← avg_const (σ := σ) 0]
      apply mono
      intro i
      unfold hit
      split <;> norm_num
    linarith [mul_le_mul_of_nonneg_right hl hn]

end TopKVoting.Mirror
