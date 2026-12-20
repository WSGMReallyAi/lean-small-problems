module

public import LeanSmallProblems.TopKVoting.Mirror

/-! # Cutting all directed failure cycles by joint-omission weight -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Cut
open Paper Linear Biased Cycles TwoOmissions
open Load (missing missing_card precedes priority favorite)

variable {k n : ℕ} (σ : Profile k n)

def inside (S : Finset (Fin n)) := univ.filter fun i => missing σ i ⊆ S

def mass (S : Finset (Fin n)) := ((inside σ S).card : ℝ) / Fintype.card σ.voters

variable {σ} {S T : Finset (Fin n)} {a b w c : Fin n} {L : ℝ}

lemma mass_avg (σ : Profile k n) (S : Finset (Fin n)) :
    mass σ S = share σ (fun i => if missing σ i ⊆ S then 1 else 0) := by
  simp [mass,inside,share]

lemma mass_pos (σ : Profile k n) (S : Finset (Fin n)) : 0 ≤ mass σ S := by
  unfold mass
  positivity

lemma mass_mono (σ : Profile k n) (h : T ⊆ S) : mass σ T ≤ mass σ S := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show inside σ T ⊆ inside σ S from fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans h⟩)

lemma loss (σ : Profile k n) (S : Finset (Fin n)) (a : Fin n) :
    mass σ S - mass σ (S.erase a) = share σ (fun i =>
      if missing σ i ⊆ S then if a ∈ missing σ i then 1 else 0 else 0) := by
  rw [mass_avg,mass_avg,← avg_sub]
  congr 1
  funext i
  have he : missing σ i ⊆ S.erase a ↔ missing σ i ⊆ S ∧ a ∉ missing σ i := by
    constructor
    · exact fun h => ⟨h.trans (erase_subset _ _),fun ha => (mem_erase.mp (h ha)).1 rfl⟩
    · exact fun h j hj => mem_erase.mpr ⟨by rintro rfl; exact h.2 hj,h.1 hj⟩
  simp only [he]
  split_ifs <;> norm_num
  all_goals tauto

lemma univ_loss (σ : Profile k n) (a : Fin n) : mass σ (univ.erase a) = cov σ a := by
  rw [mass_avg,cov]
  congr 1
  funext i
  have he : missing σ i ⊆ univ.erase a ↔ a ∈ listed σ.report i := by
    constructor
    · intro h
      by_contra hh
      exact (mem_erase.mp (h (mem_compl.mpr hh))).1 rfl
    · exact fun h j hj => mem_erase.mpr ⟨by rintro rfl; exact mem_compl.mp hj h,mem_univ _⟩
  simp [he,hit]

lemma peel (hk : k + 2 = n) (ht : T ⊆ S) (hd : 0.093 * T.card < mass σ T) :
    ∃ a ∈ T, 0.186 < mass σ S - mass σ (S.erase a) := by
  have hh : 2 * mass σ T ≤ ∑ a ∈ T, (mass σ S - mass σ (S.erase a)) := by
    simp_rw [loss]
    rw [mass_avg,← avg_mul]
    unfold share
    rw [← sum_div,sum_comm (s := T)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    by_cases h : missing σ i ⊆ T
    · simp only [h,h.trans ht,ite_true]
      rw [sum_boole,show T.filter (fun a => a ∈ missing σ i) = missing σ i from
        Subset.antisymm (fun _ ha => (mem_filter.mp ha).2)
          (fun _ ha => mem_filter.mpr ⟨h ha,ha⟩),missing_card σ hk]
      norm_num
    · rw [ite_eq_right h,mul_zero]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_contra! he
  have h := sum_le_sum (s := T) he
  rw [sum_const,nsmul_eq_mul] at h
  linarith

variable [NeZero n]

def Bad (σ : Profile k n) (L : ℝ) (T : Finset (Fin n)) :=
  T.Nonempty ∧ ∀ a ∈ T, ∃ b ∈ T, Edge σ L a b

lemma size (hl : 1.2 ≤ L) (h : Bad σ L S) : 3 ≤ S.card := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb,e⟩ := h.2 a ha
  obtain ⟨c,hc,f⟩ := h.2 b hb
  have hab := Cycles.ne hl e
  have hbc := Cycles.ne hl f
  have hac : a ≠ c := by rintro rfl; exact no_pair hl e f
  have hh : ({a,b,c} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  simpa [hab,hac,hbc] using card_le_card hh

lemma dense (hk : k + 2 = n) (hl : 1.2052 ≤ L) (h : Bad σ L S) :
    ∃ T ⊆ S, 2 ≤ T.card ∧ 0.093 * T.card < mass σ T := by
  have hl' : 1.2 ≤ L := by linarith
  obtain ⟨T,ht,hn,_,hh⟩ := Load.dense_core σ hk (size hl' h) hl' h.2
  refine ⟨T,ht,hn,?_⟩
  unfold mass
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < Fintype.card σ.voters)]
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 1 + L)
  change _ < (1 + L) * (inside σ T).card at hh
  linarith only [hh,mul_le_mul_of_nonneg_right
    (show (1 + L) * 0.093 ≤ L - 1 by linarith)
    (by positivity : (0:ℝ) ≤ Fintype.card σ.voters * (T.card : ℝ))]

/-- The obstruction to deleting j names forces at least j+1 large drops. -/
lemma chain (hk : k + 2 = n) (hl : 1.2052 ≤ L) (j : ℕ)
    (survive : ∀ U ⊆ S, S.card ≤ U.card + j → ∃ T ⊆ U, Bad σ L T) :
    0.186 * (j + (1:ℝ)) < mass σ S := by
  induction j generalizing S with
  | zero =>
    obtain ⟨T,ht,h⟩ := survive S (Subset.refl _) (by omega)
    obtain ⟨U,hu,_,hd⟩ := dense hk hl h
    obtain ⟨a,_,ha⟩ := peel hk (hu.trans ht) hd
    norm_num
    linarith [mass_pos σ (S.erase a)]
  | succ j ih =>
    obtain ⟨T,ht,h⟩ := survive S (Subset.refl _) (by omega)
    obtain ⟨U,hu,_,hd⟩ := dense hk hl h
    obtain ⟨a,_,ha⟩ := peel hk (hu.trans ht) hd
    have hi := ih (S := S.erase a) (fun V hv hc =>
      survive V (hv.trans (erase_subset _ _)) (by
        by_cases ham : a ∈ S
        · rw [card_erase_of_mem ham] at hc; omega
        rw [erase_eq_of_notMem ham] at hc
        omega))
    push_cast
    linarith

lemma pair_set (hk : k + 2 = n) (hl : 1.2052 ≤ L) (h : Bad σ L S)
    (hb : mass σ S ≤ 0.214) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 1.1 ≤ score σ a b ∧ 0.186 < mass σ {a,b} := by
  obtain ⟨T,ht,ht',hd⟩ := dense hk hl h
  have he : T.card = 2 := by
    by_contra hn
    have hc : (3:ℝ) ≤ T.card := by exact_mod_cast (show 3 ≤ T.card by omega)
    linarith [mass_mono σ ht]
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  have hu := ht (mem_insert_self a {b})
  have hv := ht (mem_insert_of_mem (mem_singleton_self b))
  simp [hab] at hd
  by_cases hs : 1.1 ≤ score σ a b
  · exact ⟨a,hu,b,hv,hab,hs,by linarith⟩
  · exact ⟨b,hv,a,hu,hab.symm,by linarith [both (σ := σ) (w := a) (c := b)],
      by rw [pair_comm]; linarith⟩

omit [NeZero n] in
lemma pair_iff (hk : k + 2 = n) (hab : a ≠ b) (i : σ.voters) :
    i ∈ inside σ {a,b} ↔ a ∈ missing σ i ∧ b ∈ missing σ i := by
  have he : ({a,b} : Finset (Fin n)).card = (missing σ i).card := by
    simp [hab,missing_card σ hk]
  constructor
  · intro h
    rw [eq_of_subset_of_card_le (mem_filter.mp h).2 he.le]
    simp
  · rintro ⟨ha,hb⟩
    have h : ({a,b} : Finset (Fin n)) ⊆ missing σ i := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le h he.ge).ge⟩

omit [NeZero n] in
lemma only_two (hk : k + 2 = n) {i : σ.voters} (hab : a ≠ b)
    (ha : a ∈ missing σ i) (hb : b ∈ missing σ i) :
    missing σ i ⊆ ({a,b} : Finset _) :=
  (mem_filter.mp ((pair_iff hk hab i).mpr ⟨ha,hb⟩)).2

/-- The cost of a second low radius, including the unavoidable cost on
a ballot omitting both names. -/
lemma score_bound (hl : 1.2 ≤ L) (v : Witness σ L w c) (hwb : w ≠ b)
    (hs : 1.1 ≤ score σ w b) (ht : 0.744 ≤ cov σ w) :
    1.63 * (v.x w - v.M) + 1.1 * (v.M - min v.M (v.x b)) < v.x w := by
  let A := v.x w - v.M
  let B := v.M - min v.M (v.x b)
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have hb : 0 ≤ B := sub_nonneg.mpr (min_le_left _ _)
  have h (i : σ.voters) :
      A * (2.2 * hit (listed σ.report) w i) + B * duel σ w b i ≤
        v.x w - suffix (σ.report i) v.x w + L * inversion (σ.report i) v.x := by
    have hd : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
    have hx := suffix_le (b := σ.report i) (x := v.x) (w := w) (Or.inl rfl)
    have hg := suffix_gap (σ.report i) (x := v.x) (w := w)
    have hm := mul_le_mul_of_nonneg_right hl hd
    unfold A B duel
    split
    next h =>
      rw [hit,ite_eq_left (above_mem h)]
      have hz := le_min (v.cap i (above_mem h)) (suffix_le (Or.inr h))
      linarith
    next h =>
      by_cases hi : w ∈ listed σ.report i
      · rw [hit,ite_eq_left hi,ite_eq_left (before hi hwb h)]
        linarith [v.cap i hi]
      rw [hit,ite_eq_right hi]
      split
      · linarith
      next hh =>
        have hn : b ∉ listed σ.report i := by
          intro h'
          obtain ⟨j,_,rfl⟩ := mem_map.mp h'
          exact hh (Polar.above_of_missing j hi)
        rcases min_choice v.M (v.x b) with he|he <;> rw [he] <;> linarith [v.pay i b hn]
  have hh := (mono σ h).trans_lt v.loss
  rw [avg_add,avg_mul,avg_mul,avg_mul] at hh
  change A * (2.2 * cov σ w) + B * score σ w b < v.x w at hh
  change 1.63 * A + 1.1 * B < _
  linarith only [hh,mul_le_mul_of_nonneg_left hs hb,
    mul_le_mul_of_nonneg_left (show 1.63 ≤ 2.2 * cov σ w by linarith) ha]

lemma extra (v : Witness σ L w c) (hk : k + 2 = n) (hwb : w ≠ b)
    (hq : 0.186 < mass σ {w,b}) :
    v.x w + 0.186 * (v.M - min v.M (v.x b)) ≤
      share σ (fun i => inversion (σ.report i) v.x) +
      share σ (fun i => suffix (σ.report i) v.x w) := by
  let B := v.M - min v.M (v.x b)
  have hb : 0 ≤ B := sub_nonneg.mpr (min_le_left _ _)
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hq.le hb))
  rw [mass_avg,mul_comm _ B,← avg_mul,← avg_const (σ := σ) (v.x w),← avg_add,← avg_add]
  apply mono
  intro i
  split
  next h =>
    obtain ⟨hw,hb'⟩ := (pair_iff (σ := σ) hk hwb i).mp (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hh : v.x w ≤ suffix (σ.report i) v.x w := by
      classical
      apply le_inf'
      intro d hd
      rcases (mem_filter.mp hd).2 with he|he
      · exact le_of_eq (congrArg v.x he)
      · exact (mem_compl.mp hw (above_mem he)).elim
    unfold B
    have hd : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
    rcases min_choice v.M (v.x b) with he|he <;> rw [he] <;>
      linarith [v.pay i b (mem_compl.mp hb')]
  next => linarith [suffix_gap (σ.report i) (x := v.x) (w := w)]

def Match (σ : Profile k n) (L : ℝ) (S : Finset (Fin n))
    (last : σ.voters × Fin 100 → Option (Fin n)) (w : Fin n) : Prop :=
  ∀ c ∈ S, ∀ v : Witness σ L w c, ∀ (I : Finset σ.voters) (J : Finset (Fin 100)) (C : ℝ),
    0 ≤ C →
    (∀ (i : σ.voters) (j : Fin 100) (b : Fin n), b ∈ S → w ≠ b →
      Load.charge σ w last (i,j) → b ∈ missing σ i →
      i ∈ I ∧ j ∈ J ∧ v.x w - v.x b ≤ C) →
    share σ (fun i => suffix (σ.report i) v.x w) - share σ (fun i => inversion (σ.report i) v.x)
      ≤ (I.card : ℝ) / Fintype.card σ.voters * (J.card / 100) * C

lemma match_exists (hk : k + 2 = n) (hs : 3 ≤ S.card)
    (last : σ.voters × Fin 100 → Option (Fin n)) :
    ∃ w ∈ S, Match σ L S last w := by
  classical
  choose f hf hmin using favorite σ (S := S) (by omega)
  let V := σ.voters × Fin 100
  obtain ⟨l,_,hv⟩ := veto (priority σ last) (fun j : V => f j.1) univ univ rfl univ_nonempty
  let w := f l.1
  refine ⟨w,hf _,?_⟩
  intro c hc v I J C hn hcost
  let Z (i) := suffix (σ.report i) v.x w
  let D (i) := inversion (σ.report i) v.x
  have hb (j) : v.x (f j) ≤ D j := by
    rcases hmin j c hc with he|he
    · rw [he,v.zero]; exact le_max_left _ _
    · have h := inversion_ge (x := v.x) he
      rw [v.zero,sub_zero] at h
      exact h
  have h : ∑ i : V, (Z i.1 - if i ∈ I ×ˢ J then C else 0) ≤ ∑ j : V, D j.1 := by
    apply hv
    intro i _ j _ hij
    have he (hu : w = f j.1 ∨ Above (σ.report i.1) w (f j.1)) :
        Z i.1 ≤ D j.1 := (suffix_le hu).trans (hb _)
    apply sub_le_iff_le_add.mpr
    by_cases hch : Load.charge σ w last i
    · by_cases hne : w = f j.1
      · exact le_add_of_le_of_nonneg (he (Or.inl hne)) (by split <;> simp [hn])
      have hj : f j.1 ∈ missing σ i.1 := by
        apply mem_compl.mpr
        intro h'
        have h₁ := (listed_iff _ _).mp h'
        have h₂ : k ≤ rank σ.report i.1 w :=
          not_lt.mp (fun h => mem_compl.mp hch.1 ((listed_iff _ _).mpr h))
        change priority σ last i w ≤ priority σ last i (f j.1) at hij
        unfold priority at hij
        split_ifs at hij <;> omega
      obtain ⟨hu,ht,hx⟩ := hcost i.1 i.2 (f j.1) (hf _) hne hch hj
      rw [ite_eq_left (mem_product.mpr ⟨hu,ht⟩)]
      have hz : Z i.1 ≤ v.x w := suffix_le (Or.inl rfl)
      linarith [hb j.1]
    · exact le_add_of_le_of_nonneg (he (precedes σ last i hij hch)) (by split <;> simp [hn])
  rw [sum_sub_distrib,← sum_filter,
    show univ.filter (fun i : V => i ∈ I ×ˢ J) = I ×ˢ J by ext; simp,
    sum_const,card_product,nsmul_eq_mul,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.cast_mul,← mul_sum] at h
  change share σ Z - share σ D ≤ _
  unfold share
  have hp : (0:ℝ) < Fintype.card σ.voters := by positivity
  field_simp
  linarith

omit [NeZero n] in
lemma numerical {A B D Z X : ℝ} (hl : 1.2052 ≤ L) (hd : 0 ≤ D)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : A + B ≤ X)
    (hz : X + 0.186 * B ≤ D + Z) (hf : L * D < Z)
    (h : (1.63 * A + 1.1 * B < X ∧ Z - D ≤ 0.116 * (A + B)) ∨
      (A ≤ 0.61 * X ∧ Z - D ≤ 0.099 * (A + B))) : False := by
  have h₀ : 0.093 * (X + 0.186 * B) < Z - D := by
    linarith [mul_le_mul_of_nonneg_right hl hd]
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith

lemma small_gap (hl : 1.2052 ≤ L) (v : Witness σ L w c) (ht : 0.744 ≤ cov σ w) :
    v.x w - v.M ≤ 0.61 * v.x w := by
  let A := v.x w - v.M
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have h (i : σ.voters) :
      A * (2.2052 * hit (listed σ.report) w i) ≤
        v.x w - suffix (σ.report i) v.x w + L * inversion (σ.report i) v.x := by
    have hd : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
    have hx := suffix_le (b := σ.report i) (x := v.x) (w := w) (Or.inl rfl)
    have hg := suffix_gap (σ.report i) (x := v.x) (w := w)
    have hm := mul_le_mul_of_nonneg_right hl hd
    unfold A hit
    split
    next hi => linarith [v.cap i hi]
    next => linarith
  have hh := (mono σ h).trans_lt v.loss
  rw [avg_mul,avg_mul] at hh
  change A * (2.2052 * cov σ w) < v.x w at hh
  change A ≤ 0.61 * v.x w
  linarith [mul_le_mul_of_nonneg_left ht ha]

open Classical in
def favor (σ : Profile k n) (a b : Fin n) (j : σ.voters × Fin 100) : Option (Fin n) :=
  if a ∈ missing σ j.1 then
    if b ∈ missing σ j.1 ∧ j.2 < 54 then some b else some a
  else some b

lemma clash (hk : k + 2 = n) (hl : 1.2052 ≤ L) (hwb : w ≠ b)
    (hq : 0.186 < mass σ {w,b}) (ht : 0.744 ≤ cov σ w)
    (e : Edge σ L w c) (hc : c ∈ S)
    {last : σ.voters × Fin 100 → Option (Fin n)} (hm : Match σ L S last w)
    (J : Finset (Fin 100))
    (hcst : ∀ i j, Load.charge σ w last (i, j) → b ∈ missing σ i ∧ j ∈ J)
    (hcaps : (1.1 ≤ score σ w b ∧ mass σ {w,b} * (J.card / (100 : ℝ)) ≤ 0.116) ∨
      mass σ {w,b} * (J.card / (100 : ℝ)) ≤ 0.099) : False := by
  obtain ⟨v⟩ := witness (by linarith) e
  let A := v.x w - v.M
  let B := v.M - min v.M (v.x b)
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have hb : 0 ≤ B := sub_nonneg.mpr (min_le_left _ _)
  have h := hm c hc v (inside σ {w,b}) J (A + B) (add_nonneg ha hb) (by
    intro i j x _ hne hch hx
    obtain ⟨hb',hj⟩ := hcst i j hch
    have hi := (pair_iff (σ := σ) hk hwb i).mpr ⟨hch.1,hb'⟩
    have hx' := (mem_filter.mp hi).2 hx
    simp only [mem_insert,mem_singleton,hne.symm,false_or] at hx'
    subst x
    refine ⟨hi,hj,?_⟩
    unfold A B
    linarith [min_le_right v.M (v.x b)])
  have hf := v.loss
  rw [avg_add,avg_sub,avg_const,avg_mul] at hf
  have hd : 0 ≤ share σ (fun i => inversion (σ.report i) v.x) :=
    div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (by positivity)
  refine numerical hl hd ha hb ?_ (extra v hk hwb hq) (by linarith) ?_
  · unfold A B
    linarith [le_min v.nonneg (v.pos b)]
  rcases hcaps with ⟨hs,hu⟩|hu
  · exact Or.inl ⟨score_bound (by linarith) v hwb hs ht,
      h.trans (mul_le_mul_of_nonneg_right hu (add_nonneg ha hb))⟩
  · exact Or.inr ⟨small_gap hl v ht,
      h.trans (mul_le_mul_of_nonneg_right hu (add_nonneg ha hb))⟩

lemma sparse (hk : k + 2 = n) (hl : 1.2052 ≤ L) (ht : ∀ w, 0.744 ≤ cov σ w)
    (h : Bad σ L S) : 0.214 < mass σ S := by
  classical
  by_contra! hm
  obtain ⟨a,ha,b,hb,hab,hs,hq⟩ := pair_set hk hl h hm
  have sub : ({a,b} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hmax := (mass_mono σ sub).trans hm
  obtain ⟨w,hw,hw'⟩ := match_exists (σ := σ) (L := L) hk
    (size (by linarith) h) (favor σ a b)
  obtain ⟨c,hc,e⟩ := h.2 w hw
  by_cases hwa : w = a
  · subst w
    refine clash hk hl hab hq (ht _) e hc hw' (Iio 54) ?_ (Or.inl ⟨hs,?_⟩)
    · rintro i j ⟨hi,hne⟩
      simp only [favor,hi,ite_true] at hne
      split at hne
      next h' => exact ⟨h'.1,mem_Iio.mpr h'.2⟩
      next => contradiction
    · rw [Fin.card_Iio]
      norm_num
      linarith
  by_cases hwb : w = b
  · subst w
    rw [pair_comm] at hq hmax
    refine clash hk hl hab.symm hq (ht _) e hc hw' (Ici 54) ?_ (Or.inr ?_)
    · rintro i j ⟨hi,hne⟩
      simp only [favor,hi,true_and] at hne
      split_ifs at hne with ha' hj <;> try contradiction
      exact ⟨ha',mem_Ici.mpr (not_lt.mp hj)⟩
    · rw [Fin.card_Ici]
      norm_num
      linarith
  obtain ⟨v⟩ := witness (by linarith) e
  let I := inside σ S \ inside σ {a,b}
  have r : (I.card : ℝ) / Fintype.card σ.voters ≤ 0.028 := by
    have hi : inside σ {a,b} ⊆ inside σ S := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans sub⟩
    rw [show I = inside σ S \ inside σ {a,b} from rfl,card_sdiff_of_subset hi,
      Nat.cast_sub (card_le_card hi),sub_div]
    unfold mass at hm hq
    linarith
  have h₀ := hw' c hc v I univ (v.x w) (v.pos _) (by
    intro i j u hu hwu hch hum
    have ht' : ({w,u} : Finset _) ⊆ S := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(only_two hk hwu hch.1 hum).trans ht'⟩,
      ?_⟩,mem_univ _,sub_le_self _ (v.pos _)⟩
    intro hi
    have := (mem_filter.mp hi).2 hch.1
    simp [hwa,hwb] at this)
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat,div_self (by norm_num : (100:ℝ) ≠ 0),
    mul_one] at h₀
  have hh := v.loss
  rw [avg_add,avg_sub,avg_const,avg_mul] at hh
  have hd : 0 ≤ share σ (fun i => inversion (σ.report i) v.x) :=
    div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (by positivity)
  have hg := mono σ (fun i => suffix_gap (σ.report i) (x := v.x) (w := w))
  rw [avg_sub,avg_const] at hg
  linarith [mul_le_mul_of_nonneg_right r (v.pos w),mul_le_mul_of_nonneg_right hl hd]

lemma sharp_chain (hk : k + 2 = n) (hl : 1.2052 ≤ L) (ht : ∀ w, 0.744 ≤ cov σ w)
    (j : ℕ) (survive : ∀ U ⊆ S, S.card ≤ U.card + j → ∃ T ⊆ U, Bad σ L T) :
    0.214 + 0.186 * j < mass σ S := by
  induction j generalizing S with
  | zero =>
    obtain ⟨T,ht',h⟩ := survive S (Subset.refl _) (by omega)
    simpa using (sparse hk hl ht h).trans_le (mass_mono σ ht')
  | succ j ih =>
    obtain ⟨T,ht',h⟩ := survive S (Subset.refl _) (by omega)
    obtain ⟨U,hu,_,hd⟩ := dense hk hl h
    obtain ⟨a,ha,h₀⟩ := peel hk (hu.trans ht') hd
    have hi := ih (S := S.erase a) (fun V hv hc =>
      survive V (hv.trans (erase_subset _ _)) (by
        rw [card_erase_of_mem (ht' (hu ha))] at hc; omega))
    push_cast
    linarith

/-- Deleting at most four names kills every directed cycle. No upper
bound on cycle length or local certificate hypothesis is required. -/
theorem four (hk : k + 2 = n) (hl : 1.2052 ≤ L) (hi : L ≤ 1.206) (σ : Profile k n) :
    ∃ U : Finset (Fin n), n ≤ U.card + 4 ∧ ∀ T ⊆ U, ¬ Bad σ L T := by
  classical
  by_contra! survive
  have hs (a : Fin n) : ∀ U ⊆ univ.erase a, (univ.erase a).card ≤ U.card + 3 →
      ∃ T ⊆ U, Bad σ L T := by
    intro U _ h
    rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin] at h
    exact survive U (by omega)
  have hc (a : Fin n) : 0.744 ≤ cov σ a := by
    have h := chain hk hl 3 (hs a)
    rw [univ_loss] at h
    norm_num at h
    linarith
  obtain ⟨S,_,h⟩ := survive univ (by simp)
  obtain ⟨a,_,ha⟩ := Mirror.bottleneck hk (size (by linarith) h) (by linarith) hi h.2
  have h₀ := sharp_chain hk hl hc 3 (hs a)
  rw [univ_loss] at h₀
  norm_num at h₀
  linarith [mul_lt_mul_of_pos_left h₀ (by linarith : 0 < 3 - L)]

theorem cubic (hk : k + 2 = n) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (σ : Profile k n) :
    ∃ U : Finset (Fin n), n ≤ U.card + 4 ∧ ∀ T ⊆ U, ¬ Bad σ L T := by
  apply four hk _ hi
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < L ^ 2),
    mul_lt_mul_of_pos_right h (by linarith : 0 < L)]


lemma high_only (hk : k + 2 = n) (hl : 1.2052 ≤ L) (hi : L ≤ 1.206)
    (σ : Profile k n) :
    ∃ U : Finset (Fin n), n ≤ U.card + 4 ∧ (∀ w ∈ U, High σ L w) ∧
      ∀ T ⊆ U, ¬ Bad σ L T := by
  classical
  let H := univ.filter fun w => High σ L w
  have mem (w) (hw : w ∈ H) : High σ L w := (mem_filter.mp hw).2
  have low (w) (hw : w ∈ Hᶜ) : cov σ w < 0.454 := by
    have hh : ¬ High σ L w := fun e => mem_compl.mp hw (mem_filter.mpr ⟨mem_univ _,e⟩)
    unfold High at hh
    by_contra! hn
    nlinarith
  by_cases hh : H = univ
  · obtain ⟨U,hu,h⟩ := four hk hl hi σ
    exact ⟨U,hu,fun w _ => mem w (by rw [hh]; simp),h⟩
  have hc : Hᶜ.Nonempty := by
    by_contra! h
    apply hh
    ext a
    simp only [mem_univ,iff_true]
    by_contra ha
    have : a ∈ Hᶜ := mem_compl.mpr ha
    simp [h] at this
  have hsm : mass σ H < 0.454 := by
    obtain ⟨a,ha⟩ := hc
    have hs : H ⊆ univ.erase a := by
      intro b hb
      exact mem_erase.mpr ⟨by rintro rfl; exact mem_compl.mp ha hb,mem_univ _⟩
    have he := mass_mono σ hs
    rw [univ_loss] at he
    exact he.trans_lt (low a ha)
  have hlt : ((Hᶜ).card : ℝ) * 0.546 < 2 * (1 - mass σ H) := by
    have hsum : ∑ _w ∈ Hᶜ, (0.546 : ℝ) < ∑ w ∈ Hᶜ, (1 - cov σ w) :=
      sum_lt_sum_of_nonempty hc (fun w hw => by linarith [low w hw])
    rw [sum_const,nsmul_eq_mul] at hsum
    apply hsum.trans_le
    rw [mass_avg,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
    simp_rw [cov,← avg_sub]
    unfold share
    rw [← sum_div,sum_comm (s := Hᶜ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    have eq : ∑ w ∈ Hᶜ, (1 - hit (listed σ.report) w i) =
        ((Hᶜ ∩ missing σ i).card : ℝ) := by
      rw [← filter_mem_eq_inter,← sum_boole]
      apply sum_congr rfl
      intro w _
      by_cases he : w ∈ listed σ.report i <;> simp [he,hit,Load.missing]
    rw [eq]
    split
    next h =>
      have he : Hᶜ ∩ missing σ i = ∅ := by
        ext a
        simp only [mem_inter,mem_compl,notMem_empty,iff_false]
        exact fun ha => ha.1 (h ha.2)
      simp [he]
    next =>
      have he := card_le_card (inter_subset_right (s₁ := Hᶜ) (s₂ := missing σ i))
      rw [missing_card σ hk] at he
      norm_num
      exact_mod_cast he
  have h3 : (Hᶜ).card ≤ 3 := by
    by_contra! he
    linarith [mass_pos σ H,show (4 : ℝ) ≤ (Hᶜ).card by exact_mod_cast he]
  have hcard : (Hᶜ).card + H.card = n := by simp
  by_contra! fail
  have hsurv (U : Finset (Fin n)) (hu : U ⊆ H) (hn : n ≤ U.card + 4) :
      ∃ T ⊆ U, Bad σ L T := fail U hn (fun a ha => mem a (hu ha))
  by_cases ht : (Hᶜ).card ≤ 2
  · have h' := chain hk hl (S := H) 2 (fun U hu he => hsurv U hu (by omega))
    norm_num at h'
    linarith
  have h' := chain hk hl (S := H) 1 (fun U hu he => hsurv U hu (by omega))
  rw [show (Hᶜ).card = 3 by omega] at hlt
  norm_num at h' hlt
  linarith

/-- One fixed winner handles every radius vector with at least one zero
outside a fixed set of at most four names. -/
theorem except_four (hn : 7 ≤ n) (hk : k + 2 = n) (lo : 1.205 ≤ L) (hi : L ≤ 1.206)
    (he : L ^ 3 + L ^ 2 - L = 2) (σ : Profile k n) :
    ∃ F : Finset (Fin n), F.card ≤ 4 ∧ ∃ w ∉ F, Load.Good σ Fᶜ L w := by
  classical
  have hl : 1.2052 ≤ L := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < L ^ 2),
      mul_lt_mul_of_pos_right h (by linarith : 0 < L)]
  obtain ⟨U,hu,hh,h⟩ := high_only hk hl hi σ
  have hsafe : ∃ w ∈ U, ∀ c ∈ U, ¬ Edge σ L w c := by
    by_contra! hf
    exact h U (Subset.refl _) ⟨card_pos.mp (by omega),hf⟩
  obtain ⟨w,hw,hc⟩ := hsafe
  refine ⟨Uᶜ,by rw [card_compl,Fintype.card_fin]; omega,
    w,by simp [hw],?_⟩
  rw [compl_compl]
  rintro x hx ⟨c,ht,hz⟩
  by_contra! he'
  exact hc c ht ⟨hh w hw,x,hx,hz,he'⟩

end TopKVoting.Cut
