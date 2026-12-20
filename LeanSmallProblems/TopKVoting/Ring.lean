module

public import LeanSmallProblems.TopKVoting.Bridge

/-! # Expanding a set of low-coverage vertices inside a minimal failure cycle -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.RingCut
open Paper Polar Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut

variable {k n : ℕ} {σ : Profile k n} {a b c d : Fin n} {L s t : ℝ}
  {S : Finset (Fin n)} {g : Fin n → Fin n}

/-- Two different reference names charge disjoint ballots to the same edge. -/
lemma double_charge (hk : k + 2 = n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pair σ b c + pair σ b d ≤ h σ a b := by
  change share σ (fun i => (1 - hit (listed σ.report) b i) *
    (1 - hit (listed σ.report) c i)) + share σ (fun i =>
    (1 - hit (listed σ.report) b i) * (1 - hit (listed σ.report) d i)) ≤ _
  rw [← avg_add]
  apply mono
  intro i
  have hj (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hy : y ∉ listed σ.report i) (hz : z ∉ listed σ.report i) :
      x ∈ listed σ.report i := by
    by_contra hx
    have hs : ({x,y,z} : Finset _) ⊆ (listed σ.report i)ᶜ := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rw [mem_compl]
      rcases hu with rfl|rfl|rfl <;> assumption
    have hcard := card_le_card hs
    rw [card_compl] at hcard
    simp [hxy,hxz,hyz,listed] at hcard
    omega
  have hp (ha : a ∈ listed σ.report i) (hb : b ∉ listed σ.report i) :
      Above (σ.report i) a b := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    exact above_of_missing j hb
  by_cases hb : b ∈ listed σ.report i
  · simp [hit,hb,Paths.cmp]; split <;> norm_num
  by_cases hc : c ∈ listed σ.report i
  · by_cases hd : d ∈ listed σ.report i
    · simp [hit,hb,hc,hd,Paths.cmp]; split <;> norm_num
    simp [hit,hb,hc,hd,Paths.cmp,hp (hj a b d hab had hbd hb hd) hb]
  have hd := hj d b c hbd.symm hcd.symm hbc hb hc
  simp [hit,hb,hc,hd,Paths.cmp,hp (hj a b c hab hac hbc hb hc) hb]

variable [NeZero n]

/-- We fix ONE internal successor at every vertex before testing any cut. -/
def Core (σ : Profile k n) (L : ℝ) (S : Finset (Fin n)) (g : Fin n → Fin n) :=
  S.Nonempty ∧ (∀ a ∈ S, g a ∈ S ∧ Edge σ L a (g a)) ∧
    ∀ T ⊂ S, ¬ Bad σ L T

lemma core_of_bad (bad : Bad σ L S) : ∃ U g, Core σ L U g := by
  classical
  let B := univ.filter fun T => Bad σ L T
  obtain ⟨U,hU,hmin⟩ := exists_min_image B Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have hu := (mem_filter.mp hU).2
  choose f hf he using fun i : U => hu.2 i i.property
  let g (a : Fin n) := if ha : a ∈ U then f ⟨a,ha⟩ else a
  refine ⟨U,g,hu.1,?_,fun T ht h => (card_lt_card ht).not_ge
    (hmin T (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  intro a ha
  simpa only [g,dite_eq_left ha] using And.intro (hf ⟨a,ha⟩) (he ⟨a,ha⟩)

def Cross (σ : Profile k n) (L : ℝ) (g : Fin n → Fin n) (c a : Fin n) :=
  a ≠ c ∧ g a ≠ c ∧ step L (cov σ c) ≤ h σ a c ∧ h σ (g a) c < step L (cov σ c)


lemma start_cross (lo : 1.2 ≤ L) (hu : Core σ L S g) (hc : c ∈ S)
    (hstart : step L (cov σ c) ≤ h σ (g c) c) :
    ∃ a ∈ S, Cross σ L g c a := by
  classical
  let T := S.filter fun a => a ≠ c ∧ step L (cov σ c) ≤ h σ a c
  have hsub : T ⊂ S := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hc)).2.1 rfl⟩
  obtain ⟨hd,ed⟩ := hu.2.1 c hc
  have hn := (Cycles.ne lo ed).symm
  by_contra! hno
  apply hu.2.2 T hsub
  refine ⟨⟨_,mem_filter.mpr ⟨hd,hn,hstart⟩⟩,?_⟩
  intro a ha
  obtain ⟨ha,hac,hh⟩ := mem_filter.mp ha
  obtain ⟨hb,he⟩ := hu.2.1 a ha
  have hbc : g a ≠ c := by
    intro eq
    rw [← eq] at hh
    exact (Bridge.incoming lo he).not_ge hh
  exact ⟨g a,mem_filter.mpr ⟨hb,hbc,le_of_not_gt fun h => hno a ha ⟨hac,hbc,hh,h⟩⟩,he⟩

lemma crossing (lo : 1.2 ≤ L) (hu : Core σ L S g) (hc : c ∈ S)
    (hr : 1 ≤ (L ^ 2 + L - 1) * (1 - cov σ c)) :
    ∃ a ∈ S, Cross σ L g c a := by
  obtain ⟨hd,ed⟩ := hu.2.1 c hc
  have hn := (Cycles.ne lo ed).symm
  have hstart : step L (cov σ c) ≤ h σ (g c) c := by
    by_contra! e
    have he := AllSizes.weak_edge (by linarith) ed
    unfold step at e
    linarith only [Bridge.opposite (σ := σ) (show 1 ≤ L by linarith) hn.symm,
      he,e,hr,mul_le_mul_of_nonneg_left e.le (show 0 ≤ L by linarith)]
  exact start_cross lo hu hc hstart

/-- The crossing source need not cover the reference. -/
lemma expense (hk : k + 2 = n) (lo : 1.2 ≤ L) (e : Edge σ L a (g a))
    (x : Cross σ L g c a) :
    L - (1 + L) * cov σ c < pair σ (g a) c ∧ pair σ (g a) c ≤ h σ a (g a) ∧
    (h σ a (g a) < step L (step L (cov σ c)) ∨ cov σ a + h σ a (g a) < 2 - L) := by
  obtain ⟨hac,hbc,ha,hb⟩ := x
  have hj := third (σ := σ) hk (Cycles.ne lo e) hac hbc
  refine ⟨?_,hj,?_⟩
  · unfold step at hb
    linarith only [Bridge.joint (σ := σ) hbc,hb]
  by_cases he : h σ a (g a) < step L (h σ (g a) c)
  · exact Or.inl (he.trans (grow lo hb))
  have ht : 1 ≤ test σ L a c := le_of_not_gt fun h =>
    ha.not_gt (AllSizes.weak_bound (by linarith) h)
  have hf := path_loss lo e hbc hac ht (not_lt.mp he)
  have ho := Link.disjoint (σ := σ) (a := a) (b := g a) (c := c)
  unfold step at hf
  right
  linarith only [hf,mul_le_mul_of_nonneg_left ho (show 0 ≤ L by linarith),
    mul_le_mul_of_nonneg_left (hb.le.trans ha) (show 0 ≤ L by linarith)]

/-- An exceptional set of references cannot all be charged to one cheap edge. -/
lemma unique (hk : k + 2 = n) (lo : 1.2 ≤ L) (e : Edge σ L a (g a))
    (hc : Cross σ L g c a) (hd : Cross σ L g d a)
    (hcap : h σ a (g a) ≤ 2 * L - (1 + L) * (cov σ c + cov σ d)) : c = d := by
  by_contra ne
  have hq := double_charge (σ := σ) hk (Cycles.ne lo e) hc.1 hd.1 hc.2.1 hd.2.1 ne
  linarith only [hq,hcap,(expense hk lo e hc).1,(expense hk lo e hd).1]

open Classical in
def layer (σ : Profile k n) (S : Finset (Fin n)) (t : ℝ) :=
  S.filter fun a => cov σ a ≤ t

/-- A profile-dependent expansion rule. The edge used for one reference
cannot be changed when the next reference is considered. -/
lemma expand (hk : k + 2 = n) (lo : 1.2 ≤ L) (hu : Core σ L S g)
    (hr : ∀ c ∈ S, cov σ c ≤ t → 1 ≤ (L ^ 2 + L - 1) * (1 - cov σ c))
    {w : Fin n} (hw : w ∈ S) (hs : cov σ w ≤ s)
    (rule : ∀ c ∈ S, cov σ c ≤ t → ∀ a ∈ S, Cross σ L g c a →
      cov σ a ≤ s ∧ h σ a (g a) ≤ 2 * (L - (1 + L) * t) ∧ a ≠ w) :
    (layer σ S t).card + 1 ≤ (layer σ S s).card := by
  classical
  have hx (i : layer σ S t) := mem_filter.mp i.property
  choose f hf he using fun i : layer σ S t =>
    crossing lo hu (hx i).1 (hr _ (hx i).1 (hx i).2)
  have hy (i : layer σ S t) := rule _ (hx i).1 (hx i).2 _ (hf i) (he i)
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    have hj := he j
    rw [← eq] at hj
    apply unique hk lo (hu.2.1 _ (hf i)).2 (he i) hj
    linarith only [(hy i).2.1, mul_le_mul_of_nonneg_left (add_le_add (hx i).2 (hx j).2)
      (show 0 ≤ 1 + L by linarith)]
  have sub : univ.image f ⊆ (layer σ S s).erase w := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨(hy i).2.2,mem_filter.mpr ⟨hf i,(hy i).1⟩⟩
  have h := card_le_card sub
  have hw' : w ∈ layer σ S s := mem_filter.mpr ⟨hw,hs⟩
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at h
  exact (h.trans_lt (card_erase_lt_of_mem hw'))

omit [NeZero n] in
lemma capacity (hk : k + 2 = n) (σ : Profile k n) (S : Finset (Fin n)) (t : ℝ) :
    (layer σ S t).card * (1 - t) ≤ (2 : ℝ) := by
  classical
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have ht : ∑ a, cov σ a = (k : ℝ) := by
    change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hp.ne']
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun i => 1 - cov σ i)
    (subset_univ (layer σ S t)) (fun i _ _ => by
      linarith only [together σ i i,pair_pos σ i i])
  have hc := sum_le_sum (s := layer σ S t) (f := fun _ => 1 - t)
    (g := fun i => 1 - cov σ i) (fun i hi => sub_le_sub_left (mem_filter.mp hi).2 1)
  replace hb := hc.trans hb
  conv_rhs at hb => rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,ht]
  rw [sum_const,nsmul_eq_mul] at hb
  linarith only [hb,show (k : ℝ) + 2 = n by exact_mod_cast hk]

/-- A ticket winner surviving a failure must have considerable support
against every other remaining name. -/
lemma seed (hk : k + 2 = n) (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35)
    (hu : Core σ L S g) :
    ∃ w ∈ S, (3 + L) * cov σ w < 9 - 5 * L ∧ 1 - cov σ w ≤ 2 * h σ w (g w) := by
  have bad : Bad σ L S := ⟨hu.1,fun a ha => ⟨_,hu.2.1 a ha⟩⟩
  obtain ⟨w,hw,ht⟩ := Mirror.ticket σ hk (Pairs.size_one (by linarith) bad)
  obtain ⟨hb,e⟩ := hu.2.1 w hw
  refine ⟨w,hw,lt_of_not_ge (fun h => Bridge.ticket_safe hk lo hi hw ht hb h e),?_⟩
  linarith only [Block.support hk hw ht hb (Cycles.ne (by linarith) e),
    AllSizes.internal_le σ S w]

/-- Numerical conditions for one step. -/
def StepOK (L r t s : ℝ) :=
  1 ≤ (L ^ 2 + L - 1) * (1 - t) ∧
  step L (step L t) ≤ L - (1 + L) * t ∧
  2 - 2 * L + (1 + L) * t ≤ s ∧
  2 - L - r ≤ 2 * (L - (1 + L) * t)

lemma grow_layer {r : ℝ} (hk : k + 2 = n) (lo : 1.2 ≤ L) (hu : Core σ L S g)
    (hr : ∀ a ∈ S, r ≤ cov σ a)
    {w : Fin n} (hw : w ∈ S) (hs : cov σ w ≤ s)
    (hwg : 2 - L - r ≤ h σ w (g w)) (ok : StepOK L r t s) :
    (layer σ S t).card + 1 ≤ (layer σ S s).card := by
  obtain ⟨hrv,hf,hg,hq⟩ := ok
  refine expand hk lo hu (fun c _ hc => ?_) hw hs ?_
  · exact hrv.trans (mul_le_mul_of_nonneg_left (by linarith) (by nlinarith))
  intro c _ hct a ha cross
  obtain ⟨hj,hb,hd⟩ := expense hk lo (hu.2.1 a ha).2 cross
  have hm : L - (1 + L) * t < h σ a (g a) := by
    linarith only [hj,hb,mul_le_mul_of_nonneg_left hct (show 0 ≤ 1 + L by linarith)]
  have he := hd.resolve_left (by
    unfold step at *
    linarith only [hf,hm,mul_le_mul_of_nonneg_left hct (sq_nonneg L)])
  refine ⟨by linarith only [hg,he,hm],by linarith only [hr a ha,he,hq],?_⟩
  rintro rfl
  linarith only [he,hr _ ha,hwg]

/-- The number of steps can be chosen freely. -/
theorem expansion {r : ℝ} (hk : k + 2 = n) (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35)
    (hu : Core σ L S g) (hr : r * (1 + L) ≤ 1)
    (v : ℕ → ℝ) (j : ℕ) (base : 9 - 5 * L ≤ (3 + L) * v 0)
    (small : 2 * (2 - L - r) ≤ 1 - v 0)
    (step : ∀ i < j, v 0 ≤ v (i + 1) ∧ StepOK L r (v i) (v (i + 1))) :
    j + 1 ≤ (layer σ S (v j)).card := by
  obtain ⟨w,hw,ht,hg⟩ := seed hk lo hi hu
  have hwv : cov σ w ≤ v 0 :=
    le_of_mul_le_mul_left (ht.le.trans base) (by linarith)
  have hmin (a) (ha : a ∈ S) : r ≤ cov σ a := by
    have he := (hu.2.1 a ha).2.1
    rw [mul_comm] at hr
    exact le_of_mul_le_mul_left (hr.trans he) (by linarith)
  induction j with
  | zero => exact card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hwv⟩⟩
  | succ j ih =>
    have h := ih (fun i hi => step i (by omega))
    have h' := grow_layer hk (by linarith) hu hmin hw (hwv.trans (step j (by omega)).1)
      (by linarith only [small,hg,hwv]) (step j (by omega)).2
    omega

/-- A profile can use the observed layer size instead of the universal
omission bound. -/
theorem exclude {r : ℝ} (hk : k + 2 = n) (lo : 4 / 3 ≤ L) (hi : L ≤ 1.35)
    (hr : r * (1 + L) ≤ 1)
    (v : ℕ → ℝ) (j : ℕ) (base : 9 - 5 * L ≤ (3 + L) * v 0)
    (small : 2 * (2 - L - r) ≤ 1 - v 0)
    (step : ∀ i < j, v 0 ≤ v (i + 1) ∧ StepOK L r (v i) (v (i + 1)))
    (few : (layer σ univ (v j)).card ≤ j) : ¬ Bad σ L S := by
  intro bad
  obtain ⟨T,f,hu⟩ := core_of_bad bad
  have h := expansion hk lo hi hu hr v j base small step
  have sub : layer σ T (v j) ⊆ layer σ univ (v j) :=
    filter_subset_filter _ (subset_univ _)
  exact (Nat.not_succ_le_self j) (h.trans ((card_le_card sub).trans few))

def budget : ℝ := 134939 / 100000
def levels : ℕ → ℝ
  | 0 => 0.518016
  | 1 => 0.518242
  | 2 => 0.518773
  | 3 => 0.520021
  | _ => 0.523

lemma parameters : 4 / 3 ≤ budget ∧ budget ≤ 1.35 ∧ 0.425 * (1 + budget) ≤ 1 ∧
    9 - 5 * budget ≤ (3 + budget) * levels 0 ∧
    2 * (2 - budget - 0.425) ≤ 1 - levels 0 ∧
    ∀ i < 4, levels 0 ≤ levels (i + 1) ∧ StepOK budget 0.425 (levels i) (levels (i + 1)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [budget,levels]
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 => norm_num [levels,StepOK,PolarLimit.step,budget]
  | _ + 4 => omega

theorem acyclic (hk : k + 2 = n) (S : Finset (Fin n)) : ¬ Bad σ budget S := by
  obtain ⟨lo,hi,hr,hb,hs,h⟩ := parameters
  apply exclude hk lo hi hr levels 4 hb hs h
  have cap := capacity hk σ univ (levels 4)
  have he : levels 4 = 0.523 := rfl
  have lt : ((layer σ univ (levels 4)).card : ℝ) < 5 := by
    rw [he] at cap ⊢
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

open Bridge (Protected of_light incoming prune unique_low heavy)

/-- Under simultaneous failure every high name has a weak comparison to
a low name. No bound on the length of a path is needed. -/
lemma reaches (hk : k + 2 = n) (lo : 4 / 3 ≤ L) (ok : ∀ T, ¬ Bad σ L T)
    (bad : ∀ w, ENNReal.ofReal (1 + 2 * L) < worst σ w)
    (ha : (3 / 7) ≤ cov σ a) : ∃ c, cov σ c < (3 / 7) ∧ h σ a c < step L (cov σ c) := by
  classical
  by_contra! hcontra
  let S := univ.filter fun w => (3 / 7) ≤ cov σ w ∧
    ∀ c, cov σ c < (3 / 7) → step L (cov σ c) ≤ h σ w c
  apply ok S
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
  have hp : Protected σ L c := of_light (by linarith) (by
    unfold Bridge.light
    have hq : 0 ≤ (L - 4 / 3) * (L + 7 / 3) := by nlinarith
    refine ⟨?_,?_,?_⟩
    · nlinarith
    · linarith only [hq,mul_le_mul_of_nonneg_left hc.le (show 0 ≤ 1 + L + L ^ 2 by nlinarith)]
    · linarith only [hq,mul_le_mul_of_nonneg_left hc.le (show 0 ≤ L ^ 2 + L - 1 by nlinarith)])
  exact (prune hk (by linarith) hp (hc.le.trans ht) (htest c hc) e).2

/-- One winner for every target, with no control over the other radii. -/
theorem winner (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n)
    (lo : 4 / 3 ≤ L) (ok : ∀ T, ¬ Bad σ L T) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  by_contra! bad
  let H := univ.filter fun i => (3 / 7) ≤ cov σ i
  have hcov (i : H) : (3 / 7) ≤ cov σ i.val := (mem_filter.mp i.property).2
  choose g hg hw using fun i : H => reaches hk lo ok bad (hcov i)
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
    (lo : 4 / 3 ≤ L) (ok : ∀ T, ¬ Bad σ L T) :
    ∃ w, ∀ b, Flow.Feasible σ L w (Flow.unit b) := by
  obtain ⟨w,hw⟩ := winner σ hk hn lo ok
  exact ⟨w,(Flow.winner (by linarith : (0:ℝ) ≤ L)).mp (by rwa [← Biased.pointwise])⟩

theorem uniform_flows (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n) :
    ∃ w, ∀ b, Flow.Feasible σ budget w (Flow.unit b) :=
  flows σ hk hn parameters.1 (acyclic hk)

theorem upper (hk : k + 2 = n) (hn : 5 ≤ n) :
    Paper.W k n ≤ ENNReal.ofReal (184939 / 50000) := by
  rw [show (184939 / 50000 : ℝ) = 1 + 2 * budget by norm_num [budget],
    Flow.global_iff (by norm_num [budget])]
  exact fun σ => uniform_flows σ hk hn

theorem biased (hk : k + 2 = n) (hn : 5 ≤ n) :
    Biased.W k n ≤ ENNReal.ofReal (184939 / 50000) := by
  rw [Biased.global_eq]
  exact upper hk hn

omit [NeZero n] in
/-- At 4/3 the two scalar estimates leave a narrow interval not just for
coverage, but also for the actual comparison with the zero. -/
lemma narrow {X A h U D Z : ℝ} (ht : 1 / 2 < t) (hu : t < 7 / 13)
    (hx : 0 ≤ X) (hax : A ≤ X)
    (hf : 4 / 3 * D < Z) (hg : X + U ≤ D + Z)
    (hb : 2 * (Z - D) ≤ (1 - t) * A + U)
    (hz : A * t + (X - A) * h ≤ X - Z)
    (hc : 2 * Z ≤ 2 * ((1 - t) * A + t * (X - A)) + 3 * U) :
    5 * h + 9 * t < 6 := by
  by_contra! he
  have hn := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hax)
  rcases le_total (2 * A) X with h|h
  · have hm := mul_nonneg (show 0 ≤ 5 - 9 * t by linarith) (sub_nonneg.mpr h)
    linarith only [hn,hm,hz,hb,hg,hf]
  · have hm := mul_nonneg (show 0 ≤ 14 * t - 6 by linarith) (sub_nonneg.mpr h)
    have hy : (3 - 2 * t) * X ≤ 5 * (X - Z) := by linarith only [hn,hz,hm]
    have hc' : 2 * Z ≤ X + 3 * U := by
      linarith only [hc,mul_nonneg (show 0 ≤ 2 * t - 1 by linarith) (sub_nonneg.mpr h)]
    linarith only [hy,hc',hg,hf,mul_le_mul_of_nonneg_right hu.le hx]

lemma floor_half (hk : k + 2 = n) (hu : Core σ (4 / 3) S g) (ha : a ∈ S) :
    1 / 2 < cov σ a := by
  obtain ⟨c,hc,hmin⟩ := exists_min_image S (cov σ) hu.1
  by_contra! hn
  have hl : Bridge.light (4 / 3) (cov σ c) :=
    (Bridge.light_iff (by norm_num) (by norm_num)).mpr (by linarith [hmin a ha])
  obtain ⟨b,hb,_,hbc,hb',he⟩ := crossing (by norm_num) hu hc hl.2.2
  exact hb'.not_gt (Bridge.propagate hk (by norm_num) (of_light (by norm_num) hl)
    (hmin b hb) (hu.2.1 b hb).2 hbc he)

omit [NeZero n] in
lemma score_lower (σ : Profile k n) (a b : Fin n) :
    h σ a b + 4 / 3 * (1 - h σ b a) ≤ test σ (4 / 3) a b := by
  rw [← avg_const (σ := σ) 1,h,h,← avg_sub,← avg_mul,← avg_add]
  apply mono
  intro i
  unfold price Paths.cmp
  split_ifs <;> norm_num

/-- All the quantities below refer to one profile. The first three names
are distinct. The fourth can coincide with a. -/
def Gate (σ : Profile k n) (w a b d : Fin n) :=
  w ≠ a ∧ w ≠ b ∧ a ≠ b ∧ d ≠ w ∧ d ≠ b ∧
  1 / 2 < cov σ w ∧ cov σ w < 7 / 13 ∧
  1 - cov σ w ≤ 2 * h σ w d ∧ 5 * h σ w d + 9 * cov σ w < 6 ∧
  1 - cov σ w ≤ 2 * h σ w a ∧ 1 - cov σ w ≤ 2 * h σ w b ∧
  1 / 3 < h σ b w ∧ h σ b w < step (4 / 3) (cov σ w) ∧
  step (4 / 3) (cov σ w) ≤ h σ a w ∧
  1 / 13 < pair σ b w ∧ pair σ b w ≤ h σ a b ∧ h σ a b < 7 / 39

theorem obstruction (hk : k + 2 = n) (bad : Bad σ (4 / 3) S) :
    ∃ w a b d, Gate σ w a b d ∧ Edge σ (4 / 3) w d ∧ Edge σ (4 / 3) a b := by
  obtain ⟨T,f,hu⟩ := core_of_bad bad
  have ht : Bad σ (4 / 3) T := ⟨hu.1,fun a ha => ⟨_,hu.2.1 a ha⟩⟩
  obtain ⟨w,hw,tk⟩ := Mirror.ticket σ hk (Pairs.size_one (by norm_num) ht)
  obtain ⟨hd,ed⟩ := hu.2.1 w hw
  have low := floor_half hk hu hw
  have high : cov σ w < 7 / 13 := by
    by_contra! he
    exact Bridge.ticket_safe hk (by norm_num) (by norm_num) hw tk hd
      (by unfold Bridge.paid; linarith) ed
  have sup (b) (hb : b ∈ T) (hn : w ≠ b) : 1 - cov σ w ≤ 2 * h σ w b := by
    linarith only [Block.support hk hw tk hb hn,AllSizes.internal_le σ T w]
  have hwd := Cycles.ne (by norm_num) ed
  have sw := sup _ hd hwd
  have start : step (4 / 3) (cov σ w) ≤ h σ (f w) w := by
    unfold step
    linarith only [score_lower σ w (f w),AllSizes.weak_edge (by norm_num) ed,sw,high]
  obtain ⟨a,ha,hx⟩ := start_cross (by norm_num) hu hw start
  obtain ⟨hb,eb⟩ := hu.2.1 a ha
  obtain ⟨hq,hp,he⟩ := expense hk (by norm_num) eb hx
  obtain ⟨haw,hbw,hwa,hwb⟩ := hx
  have hl := floor_half hk hu ha
  have hj := Bridge.joint (σ := σ) hbw
  have hdb : f w ≠ f a := by rintro eq; rw [eq] at start; exact hwb.not_ge start
  refine ⟨w,a,f a,f w,?_,ed,eb⟩
  refine ⟨haw.symm,hbw.symm,Cycles.ne (by norm_num) eb,hwd.symm,hdb,low,high,sw,?_,
    sup _ ha haw.symm,sup _ hb hbw.symm,?_,hwb,hwa,?_,hp,?_⟩
  · obtain ⟨v⟩ := witness (by norm_num) ed
    obtain ⟨h₀,h₁,h₂,_,hf,hg,_,hm,hz,_⟩ := Block.account_for hk hw tk hd hwd v
    have cap := Link.capped tk hd v
    dsimp only at cap
    apply narrow low high h₀ h₂ hf hg
      (hm.trans (add_le_add (mul_le_mul_of_nonneg_right (AllSizes.internal_le σ T w) h₁)
        le_rfl)) hz
    · rw [sub_sub_cancel]; exact cap
  · by_contra! hn
    have htst : 1 ≤ test σ (4 / 3) a w := le_of_not_gt fun e =>
      hwa.not_gt (AllSizes.weak_bound (by norm_num) e)
    have hs : step (4 / 3) (h σ (f a) w) ≤ h σ a (f a) := by
      unfold step
      linarith only [hj,high,hn,hp]
    have hf := path_loss (by norm_num) eb hbw haw htst hs
    have ho := Link.disjoint (σ := σ) (a := a) (b := f a) (c := w)
    unfold step at hf hwa
    linarith only [hf,ho,hwa,hp,hj,hn,hl,low]
  · linarith only [hq,high]
  · unfold step at he hwb
    rcases he with he|he <;> linarith only [he,hl,hwb,high]

theorem at_four_thirds (hk : k + 2 = n) (hn : 5 ≤ n)
    (ok : ∀ w a b d, ¬ Gate σ w a b d) :
    ∃ w, distortion σ w ≤ ENNReal.ofReal (11 / 3) := by
  have no (S) : ¬ Bad σ (4 / 3) S := by
    intro h
    obtain ⟨w,a,b,d,hh,_⟩ := obstruction hk h
    exact ok w a b d hh
  obtain ⟨w,hw⟩ := winner σ hk hn (by norm_num) no
  exact ⟨w,by rwa [← Biased.pointwise,show (11 / 3 : ℝ) = 1 + 2 * (4 / 3) by norm_num]⟩

end TopKVoting.RingCut
