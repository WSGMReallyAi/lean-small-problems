module

public import LeanSmallProblems.TopKVoting.LongCycle

/-!
# Balancing the cost of unreported comparisons

On each ballot at most one omitted candidate can be placed last without
paying for a missing comparison. Hall's theorem allocates these last places.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Load
open Paper Linear Biased Cycles TwoOmissions

section Allocation
variable {V C : Type} [Fintype V] [DecidableEq C] (J : V → Finset C)

/-- Total number of omissions in T beyond the first per ballot. -/
def excess (T : Finset C) : ℕ := ∑ i, ((J i ∩ T).card - 1)

def countMiss (w : C) : ℕ := (univ.filter fun i => w ∈ J i).card

lemma double_count (T : Finset C) :
    ∑ w ∈ T, countMiss J w = excess J T +
      (univ.filter fun i => (J i ∩ T).Nonempty).card := by
  simp only [countMiss,card_filter,excess]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have eq : T.filter (fun w => w ∈ J i) = J i ∩ T := by ext; simp [and_comm]
  rw [sum_boole,eq,Nat.cast_id]
  split
  next h => have := card_pos.mpr h; omega
  next h => simp [not_nonempty_iff_eq_empty.mp h]

/-- Give a private last place to enough ballots for each name. -/
theorem allocate (S : Finset C) (p : ℕ)
    (cap : ∀ T ⊆ S, excess J T ≤ T.card * p) :
    ∃ last : V → Option C, ∀ w ∈ S,
      (univ.filter fun i => w ∈ J i ∧ last i ≠ some w).card ≤ p := by
  classical
  let need (w : C) := countMiss J w - p
  let tickets (T : Finset C) := T.sigma (fun w => range (need w))
  let A := ↥(tickets S)
  let label (x : A) := x.val.1
  let avail (x : A) := univ.filter (fun i => label x ∈ J i)
  have H (U : Finset A) : U.card ≤ (U.biUnion avail).card := by
    let T := U.image label
    have sub : T ⊆ S := by
      intro w hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact (mem_sigma.mp x.property).1
    have hp (w) (hw : w ∈ T) : p ≤ countMiss J w := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      have hx : x.val.2 < countMiss J (label x) - p :=
        mem_range.mp (mem_sigma.mp x.property).2
      omega
    have hc : U.card ≤ (tickets T).card := by
      apply card_le_card_of_injOn (fun x : A => x.val) _ Subtype.val_injective.injOn
      exact fun x hx => mem_sigma.mpr ⟨mem_image_of_mem label hx,(mem_sigma.mp x.property).2⟩
    have hT : (tickets T).card + T.card * p = ∑ w ∈ T, countMiss J w := by
      unfold tickets
      rw [card_sigma,← sum_const_nat (s := T) (f := fun _ => p) (fun _ _ => rfl),
        ← sum_add_distrib]
      exact sum_congr rfl fun w hw => by rw [card_range]; exact Nat.sub_add_cancel (hp w hw)
    have hu : (univ.filter fun i => (J i ∩ T).Nonempty) ⊆ U.biUnion avail := by
      intro i hi
      obtain ⟨w,hw⟩ := (mem_filter.mp hi).2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hw).1⟩⟩
    rw [double_count] at hT
    have := card_le_card hu
    have := cap T sub
    omega
  obtain ⟨f,hf,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp H
  let last (i : V) := if h : ∃ x, f x = i then some (label h.choose) else none
  have spec (x : A) : last (f x) = some (label x) := by
    have h : ∃ y, f y = f x := ⟨x,rfl⟩
    simp only [last,dite_eq_left h,hf h.choose_spec]
  refine ⟨last,?_⟩
  intro w hw
  let g (j : Fin (need w)) : A := ⟨⟨w,j.val⟩,mem_sigma.mpr ⟨hw,mem_range.mpr j.isLt⟩⟩
  have hg' : Function.Injective g := by
    intro j l e
    have h : (⟨w,j.val⟩ : Σ _ : C, ℕ) = ⟨w,l.val⟩ := congrArg Subtype.val e
    exact Fin.ext (congrArg (fun t : Σ _ : C, ℕ => t.2) h)
  let R := univ.filter fun i => w ∈ J i
  have hgood : need w ≤ (R.filter fun i => last i = some w).card := by
    rw [← Fintype.card_fin (need w),← card_univ]
    apply card_le_card_of_injOn (f ∘ g) _ (hf.comp hg').injOn
    exact fun j _ => mem_filter.mpr ⟨hg (g j),spec (g j)⟩
  have ht := card_filter_add_card_filter_not (s := R) (fun i => last i = some w)
  rw [show R.card = countMiss J w from rfl,filter_filter,filter_filter] at ht
  unfold need R at hgood
  rw [filter_filter] at hgood
  simp only [ne_eq]
  omega

end Allocation

variable {k n : ℕ} (σ : Profile k n)

def missing (i : σ.voters) := (listed σ.report i)ᶜ

/-- With two omissions a ballot contributes one exactly when both are in T. -/
def burden (T : Finset (Fin n)) := excess (missing σ) T

lemma repeat_excess (T : Finset (Fin n)) (d : ℕ) :
    excess (fun j : σ.voters × Fin d => missing σ j.1) T = burden σ T * d := by
  simp [burden,excess,Fintype.sum_prod_type,mul_sum,mul_comm]

lemma scale (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ d p : ℕ, 0 < d ∧ (∃ U ⊆ S, U.card = d ∧ burden σ U = p) ∧
      ∀ T ⊆ S, burden σ T * d ≤ T.card * p := by
  let A := S.powerset.erase ∅
  have ha : S ∈ A := mem_erase.mpr ⟨hS.ne_empty,mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨U,hu,hm⟩ := exists_max_image A (fun T => (burden σ T : ℝ) / T.card) ⟨_,ha⟩
  have hd := card_pos.mpr (ne_empty_iff_nonempty.mp (mem_erase.mp hu).1)
  refine ⟨U.card,burden σ U,hd,⟨U,mem_powerset.mp (mem_erase.mp hu).2,rfl,rfl⟩,?_⟩
  intro T ht
  rcases eq_empty_or_nonempty T with rfl|hn
  · simp [burden,excess]
  have h := hm T (mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr ht⟩)
  have hp := (div_le_div_iff₀ (by exact_mod_cast card_pos.mpr hn : (0:ℝ) < T.card)
    (by exact_mod_cast hd : (0:ℝ) < U.card)).mp h
  rw [mul_comm T.card]
  exact_mod_cast hp

variable [NeZero n]

def charge (w : Fin n) {d : ℕ} (last : σ.voters × Fin d → Option (Fin n))
    (i : σ.voters × Fin d) := w ∈ missing σ i.1 ∧ last i ≠ some w

open Classical in
def priority {d : ℕ} (last : σ.voters × Fin d → Option (Fin n))
    (i : σ.voters × Fin d) (w : Fin n) :=
  2 * rank σ.report i.1 w + if charge σ w last i then 0 else 1

omit [NeZero n] in
lemma precedes {d : ℕ} (last : σ.voters × Fin d → Option (Fin n))
    (i : σ.voters × Fin d) {w b : Fin n}
    (hp : priority σ last i w ≤ priority σ last i b) (hu : ¬ charge σ w last i) :
    w = b ∨ Above (σ.report i.1) w b := by
  classical
  by_cases hw : w = b
  · exact Or.inl hw
  right
  unfold priority at hp
  rw [ite_eq_right hu] at hp
  by_cases h : w ∈ listed σ.report i.1
  · by_contra he
    have := (lt_rank i.1).mpr (before h hw he)
    split at hp <;> omega
  have hl : last i = some w := by
    by_contra hn
    exact hu ⟨mem_compl.mpr h,hn⟩
  have ht : k ≤ rank σ.report i.1 w := not_lt.mp (fun e => h ((listed_iff _ _).mpr e))
  by_cases hb : b ∈ listed σ.report i.1
  · have := (listed_iff _ _).mp hb
    split at hp <;> omega
  have he : charge σ b last i := ⟨mem_compl.mpr hb,by simp [hl,hw]⟩
  rw [ite_eq_left he] at hp
  have hh : rank σ.report i.1 b ≤ k := by unfold rank; split <;> omega
  omega

omit [NeZero n] in
lemma favorite {S : Finset (Fin n)} (hsize : n < k + S.card) (i : σ.voters) :
    ∃ b ∈ S, ∀ c ∈ S, b = c ∨ Above (σ.report i) b c := by
  have hh : ¬ S ⊆ missing σ i := by
    intro h
    have hn := card_le_card h
    unfold missing at hn
    rw [card_compl] at hn
    simp [listed] at hn
    have hk := Fintype.card_le_of_injective _ (σ.report i).injective
    simp at hk
    omega
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hh
  obtain ⟨b,hb,hm⟩ := exists_min_image S (rank σ.report i) ⟨_,ha⟩
  have h : b ∈ listed σ.report i := (listed_iff _ _).mpr ((hm a ha).trans_lt
    ((listed_iff _ _).mp (not_not.mp fun e => ha' (mem_compl.mpr e))))
  refine ⟨b,hb,?_⟩
  intro c hc
  by_contra! hf
  exact ((lt_rank i).mpr (before h hf.1 hf.2)).not_ge (hm c hc)

lemma cancel (Z D X L : ℝ) (hL : 1 ≤ L)
    (h₁ : X ≤ Z + D) (h₂ : (1 + L) * (Z - D) ≤ (L - 1) * X) :
    Z ≤ L * D := by
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hL)]

def Good (S : Finset (Fin n)) (L : ℝ) (w : Fin n) :=
  ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∃ c ∈ S, x c = 0) →
    value σ x w ≤ ENNReal.ofReal (1 + 2 * L)

/-- Balance the maximum load over a replicated electorate, then apply veto.
The winner is chosen before the radii and the zero in S are known. -/
theorem balanced {S : Finset (Fin n)} (hsize : n < k + S.card)
    {L : ℝ} (hl : 1 ≤ L) (d p : ℕ) (hd : 0 < d)
    (cap : ∀ T ⊆ S, burden σ T * d ≤ T.card * p)
    (budget : (1 + L) * p ≤ (L - 1) * (Fintype.card σ.voters * (d : ℝ))) :
    ∃ w ∈ S, Good σ S L w := by
  classical
  let V := σ.voters × Fin d
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨last,hc⟩ := allocate (fun j : V => missing σ j.1) S p
    (fun T ht => by rw [repeat_excess]; exact cap T ht)
  choose f hf hmin using favorite σ hsize
  obtain ⟨l,_,hv⟩ := veto (priority σ last) (fun j : V => f j.1) univ univ rfl univ_nonempty
  let w := f l.1
  refine ⟨w,hf _,?_⟩
  rintro x hx ⟨c,hs,hz⟩
  let D (i : σ.voters) := inversion (σ.report i) x
  let Z (i : σ.voters) := suffix (σ.report i) x w
  have nn (i) : 0 ≤ D i := le_max_left _ _
  have zn (i) : 0 ≤ Z i := le_inf' _ _ fun a _ => hx a
  let R := univ.filter fun i : V => charge σ w last i
  have hR : R.card ≤ p := by
    apply le_trans _ (hc w (hf _))
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have h : ∑ i : V, (Z i.1 - if charge σ w last i then x w else 0) ≤
      ∑ j : V, D j.1 := by
    apply hv
    intro i _ j _ hij
    split
    · exact (sub_nonpos.mpr (suffix_le (Or.inl rfl))).trans (nn j.1)
    next hu =>
      rw [sub_zero]
      apply le_trans (suffix_le (precedes σ last i hij hu))
      rcases hmin j.1 c hs with he|he
      · rw [he,hz]
        exact nn _
      · have ht := inversion_ge (x := x) he
        rw [hz,sub_zero] at ht
        exact ht
  rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  change (d : ℝ) * (∑ i, Z i) - (R.card : ℝ) * x w ≤ d * ∑ i, D i at h
  have hp : (R.card : ℝ) ≤ p := by exact_mod_cast hR
  have hb := (mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + L by linarith)).trans budget
  have ha := sum_le_sum (s := univ) (fun i _ =>
    show x w - Z i ≤ D i from suffix_gap _)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at ha
  have hs' : ∑ i, Z i ≤ L * ∑ i, D i := by
    apply cancel _ _ ((Fintype.card σ.voters : ℝ) * x w) _ hl
    · linarith
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ) < d)
    linarith only [mul_le_mul_of_nonneg_right hb (hx w),
      mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + L by linarith)]
  apply (ratio_le (sum_nonneg fun i _ => add_nonneg (nn i)
    (mul_nonneg (by norm_num) (zn i))) (sum_nonneg fun i _ => nn i)
    (by linarith : 1 ≤ 1 + 2 * L)).mpr
  change ∑ i, (D i + 2 * Z i) ≤ (1 + 2 * L) * ∑ i, D i
  rw [sum_add_distrib,← mul_sum]
  linarith

/-- A density certificate that works for every number of omissions. -/
theorem density {S : Finset (Fin n)} (hsize : n < k + S.card)
    {L : ℝ} (hl : 1 ≤ L)
    (cap : ∀ T ⊆ S, (1 + L) * burden σ T ≤
      (L - 1) * (Fintype.card σ.voters * (T.card : ℝ))) :
    ∃ w ∈ S, Good σ S L w := by
  have hk := Fintype.card_le_of_injective _ (σ.report (Classical.arbitrary σ.voters)).injective
  simp at hk
  obtain ⟨d,p,hd,⟨U,hu,rfl,rfl⟩,hb⟩ := scale σ S (card_pos.mp (by omega))
  exact balanced σ hsize hl _ _ hd hb (cap U hu)

theorem global {L : ℝ} (hl : 1 ≤ L) (hk : 0 < k)
    (cap : ∀ T : Finset (Fin n), (1 + L) * burden σ T ≤
      (L - 1) * (Fintype.card σ.voters * (T.card : ℝ))) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (1 + 2 * L) := by
  obtain ⟨w,_,hw⟩ := density σ (S := univ) (by simp [hk]) hl (fun T _ => cap T)
  refine ⟨w,iSup_le fun x => iSup_le fun hx => iSup_le ?_⟩
  rintro ⟨a,ha⟩
  exact hw x hx ⟨a,mem_univ _,ha⟩

omit [NeZero n] in
lemma missing_card {s : ℕ} (hk : k + s = n) (i : σ.voters) :
    (missing σ i).card = s := by
  rw [missing,card_compl]
  simp [listed]
  omega

omit [NeZero n] in
lemma two (hk : k + 2 = n) (T : Finset (Fin n)) :
    burden σ T = (univ.filter fun i => missing σ i ⊆ T).card := by
  rw [burden,excess,card_filter]
  apply sum_congr rfl
  intro i _
  have h := missing_card σ hk i
  split
  next hs => rw [inter_eq_left.mpr hs,h]
  next hs =>
    have ht : (missing σ i ∩ T).card < (missing σ i).card :=
      card_lt_card ⟨inter_subset_left,fun he => hs (he.trans inter_subset_right)⟩
    omega

/-- Every set with an internal failure at every vertex contains a small
set carrying a strictly excessive share of double omissions. -/
theorem dense_core (hk : k + 2 = n) {S : Finset (Fin n)} (hs : 3 ≤ S.card)
    {L : ℝ} (hl : 1.2 ≤ L) (bad : ∀ w ∈ S, ∃ c ∈ S, Edge σ L w c) :
    ∃ T ⊆ S, 2 ≤ T.card ∧ T.card ≤ 10 ∧
      (L - 1) * (Fintype.card σ.voters * (T.card : ℝ)) <
        (1 + L) * (univ.filter fun i => missing σ i ⊆ T).card := by
  classical
  have fail : ¬ ∀ T ⊆ S, (1 + L) * burden σ T ≤
      (L - 1) * (Fintype.card σ.voters * (T.card : ℝ)) := by
    intro cap
    obtain ⟨w,hw,h⟩ := density σ (S := S) (by omega) (by linarith : 1 ≤ L) cap
    obtain ⟨c,hc,_,x,hx,hz,hf⟩ := bad w hw
    exact hf.not_ge (h x hx ⟨c,hc,hz⟩)
  push Not at fail
  obtain ⟨T,hT,h⟩ := fail
  rw [two σ hk] at h
  let A := univ.filter fun i => missing σ i ⊆ T
  have hn : (0:ℝ) < Fintype.card σ.voters := by positivity
  have hc : (A.card : ℝ) ≤ Fintype.card σ.voters := by
    exact_mod_cast (card_le_univ A)
  have hp : 0 < A.card := by
    by_contra! he
    have hz : A.card = 0 := by omega
    change _ < (1 + L) * A.card at h
    rw [hz,Nat.cast_zero,mul_zero] at h
    exact h.not_ge (mul_nonneg (by linarith) (by positivity))
  obtain ⟨i,hi⟩ := card_pos.mp hp
  have ht := card_le_card (mem_filter.mp hi).2
  rw [missing_card σ hk] at ht
  refine ⟨T,hT,ht,?_,h⟩
  by_contra! hh
  have ht' : (11:ℝ) ≤ T.card := by exact_mod_cast (show 11 ≤ T.card by omega)
  have hv := mul_le_mul_of_nonneg_left ht' hn.le
  have h0 : (1 + L) ≤ (L - 1) * 11 := by linarith
  change _ < (1 + L) * A.card at h
  linarith only [h,mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 + L by linarith),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ L - 1 by linarith),
    mul_le_mul_of_nonneg_right h0 hn.le]

omit [NeZero n] in
/-- Bounding the excess by total incidence saves one out of s omissions. -/
lemma incidence {s : ℕ} (hk : k + s = n) (T : Finset (Fin n)) :
    s * burden σ T ≤ (s - 1) * ∑ w ∈ T, countMiss (missing σ) w := by
  have hbc : ∑ w ∈ T, countMiss (missing σ) w = ∑ i, (missing σ i ∩ T).card := by
    rw [double_count,excess,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split
    next h => have := card_pos.mpr h; omega
    next h => simp [not_nonempty_iff_eq_empty.mp h]
  rw [hbc,burden,excess,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have h := card_le_card (inter_subset_left (s₁ := missing σ i) (s₂ := T))
  rw [missing_card σ hk] at h
  cases he : (missing σ i ∩ T).card with
  | zero => simp
  | succ m =>
    rw [he] at h
    rw [Nat.sub_mul,Nat.mul_succ]
    simp only [Nat.add_sub_cancel,one_mul]
    omega

/-- Every name is omitted equally often. -/
def Regular (s : ℕ) := ∀ w, n * countMiss (missing σ) w = s * Fintype.card σ.voters

omit [NeZero n] in
lemma regular_burden {s : ℕ} (hk : k + s = n) (hs : 0 < s)
    (reg : Regular σ s) (T : Finset (Fin n)) :
    n * burden σ T ≤ (s - 1) * (Fintype.card σ.voters * T.card) := by
  have he : n * ∑ w ∈ T, countMiss (missing σ) w = T.card * (s * Fintype.card σ.voters) := by
    rw [mul_sum]
    exact sum_const_nat (fun w _ => reg w)
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = n * (s * burden σ T) := by ring
    _ ≤ n * ((s - 1) * ∑ w ∈ T, countMiss (missing σ) w) :=
      Nat.mul_le_mul_left n (incidence σ hk T)
    _ = _ := by rw [← mul_assoc,mul_comm n, mul_assoc,he]; ring

/-- In a regular election, the metric distortion is at most 4n/(k+1)-1. -/
theorem regular {s : ℕ} (hk : k + s = n) (hs : 0 < s) (hpos : 0 < k)
    (reg : Regular σ s) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (4 * n / ((k : ℝ) + 1) - 1) := by
  have hn : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
  let L : ℝ := 2 * n / ((k : ℝ) + 1) - 1
  have hl : 1 ≤ L := by
    unfold L
    rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    linarith
  rw [show 4 * (n:ℝ) / ((k : ℝ) + 1) - 1 = 1 + 2 * L by unfold L; ring]
  apply global σ hl hpos
  intro T
  have hb : (n:ℝ) * burden σ T ≤ ((s : ℝ) - 1) * (Fintype.card σ.voters * (T.card : ℝ)) := by
    have h : (n:ℝ) * burden σ T ≤ ((↑(s - 1 : ℕ)):ℝ) *
        (Fintype.card σ.voters * (T.card : ℝ)) := by
      exact_mod_cast regular_burden σ hk hs reg T
    rwa [Nat.cast_sub hs,Nat.cast_one] at h
  have hs' : (s : ℝ) - 1 = n - ((k:ℝ) + 1) := by
    linarith [show (k:ℝ) + s = n by exact_mod_cast hk]
  rw [hs'] at hb
  unfold L
  field_simp
  linarith

end TopKVoting.Load
