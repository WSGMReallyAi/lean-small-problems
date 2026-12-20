module

public import LeanSmallProblems.TopKVoting.Realize
public import LeanSmallProblems.TopKVoting.SmallPolar
public import LeanSmallProblems.TopKVoting.Block
public import LeanSmallProblems.TopKVoting.Square

/-! # A size-independent bound for all biased attacks with two omissions

A weak comparison propagates backwards along real failures if its
target has sufficiently low coverage. Filtering at a minimum of the
coverage eliminates cycles without any bound on their lengths.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.AllSizes
open Paper Biased Linear TwoOmissions Cycles Paths Square PolarLimit

variable {k n : ℕ} {L r : ℝ} {σ : Profile k n} {a b c : Fin n}

lemma cert {X A U D Z m t h : ℝ} (hl : 1.406 ≤ L)
    (ht : 0.4965 ≤ t) (hm : m ≤ 1 - t)
    (hx : 0 ≤ X) (ha : 0 ≤ A) (hax : A ≤ X) (hu : 0 ≤ U)
    (hf : L * D < Z) (hg : X + U ≤ D + Z)
    (he : 2 * (Z - D) ≤ m * X) (hb : 2 * (Z - D) ≤ m * A + U)
    (hz : A * t + (X - A) * h ≤ X - Z) (hs : 2 * (1 - t - h) ≤ m) : False := by
  have hd : 0 ≤ D := by linarith [mul_le_mul_of_nonneg_right (show m ≤ 1 by linarith) hx]
  have hf' := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl hd) hf
  have ht' : A * t + (X - A) * ((1 - t) / 2) ≤ X - Z :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (sub_nonneg.mpr hax))) hz
  have h₁ := he.trans (mul_le_mul_of_nonneg_right hm hx)
  have h₂ : 2 * (Z - D) ≤ 0.5035 * A + U :=
    hb.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) ha) le_rfl)
  have hA : X ≤ 3 * A := by
    linarith only [ht',h₁,h₂,hu,hf',hg,hx,mul_le_mul_of_nonneg_right ht ha]
  linarith only [ht',h₂,hu,hf',hg,hx,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hA)]

lemma weak_bound (hl : 1 ≤ L) (hw : test σ L b c < 1) :
    h σ b c < step L (cov σ c) := by
  have hh : h σ b c + L * (1 - cov σ c) ≤ test σ L b c := by
    rw [← avg_const (σ := σ) 1,cov,← avg_sub,← avg_mul,h,← avg_add]
    apply TwoOmissions.mono
    intro i
    by_cases hc : c ∈ listed σ.report i
    · rw [hit,ite_eq_left hc]
      unfold Paths.cmp price
      split_ifs <;> linarith
    have hn : ¬ Above (σ.report i) c b := fun he => hc (above_mem he)
    rw [hit,ite_eq_right hc]
    unfold Paths.cmp price
    split_ifs <;> linarith
  unfold step
  linarith

variable [NeZero n]

lemma weak_edge (hl : 1 ≤ L) (e : Edge σ L a b) : test σ L a b < 1 := by
  classical
  apply lt_of_le_of_lt _ (Pairs.duel_lt hl e)
  apply TwoOmissions.mono
  intro i
  by_cases ha : Above (σ.report i) a b
  · have hn : ¬ Above (σ.report i) b a := fun h =>
      ((lt_rank i).mpr h).not_ge ((lt_rank i).mpr ha).le
    simp [price,Pairs.payDuel,Pairs.costAt,ha,hn,hit,above_mem ha,add_comm]
  unfold price Pairs.payDuel Pairs.costAt hit
  split_ifs <;> linarith

/-- A low-coverage target cannot separate the ends of a real failure edge
when the source has at least as much coverage as the target. -/
lemma propagate (hk : k + 2 = n) (lo : 1.406 ≤ L)
    (hc : cov σ c ≤ 0.4965) (hca : cov σ c ≤ cov σ a)
    (e : Edge σ L a b) (hb : b ≠ c) (hw : test σ L b c < 1) :
    test σ L a c < 1 := by
  have hl : 1.2 ≤ L := by linarith
  have hl' : 1 ≤ L := by linarith
  have hac : a ≠ c := by
    rintro rfl
    exact hw.not_ge (back hl e)
  have ht : L - (1 + L) * cov σ c < pair σ b c :=
    lt_of_not_ge fun h => hw.not_ge (test_low hl' h)
  have h₁ := ht.trans_le (third (σ := σ) hk (Cycles.ne hl e) hac hb)
  have h₂ := weak_bound hl' hw
  unfold step at h₂
  have h₃ : 0.211421 < h σ a b := by
    nlinarith only [h₁,hc,lo,mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ 1 - cov σ c by linarith)]
  have h₄ : h σ b c < 0.292079 := by
    nlinarith only [h₂,hc,lo,mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ 1 - cov σ c by linarith)]
  by_contra! ht'
  rcases descent hl e hb hac ht' with hh|hh
  · unfold step at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 1 - h σ b c by linarith)]
  · have he : cov σ c + (1 + L) * h σ a b < 2 - L + L * h σ b c := by linarith
    have h₅ : 0.4965 + (1 + L) * 0.211421 < 2 - L + L * 0.292079 := by
      have h₆ : 0.211421 + (0.4965 - cov σ c) ≤ h σ a b := by
        nlinarith only [h₁,hc,lo,mul_nonneg (sub_nonneg.mpr lo)
          (show 0 ≤ 1 - cov σ c by linarith)]
      nlinarith only [he,h₆,mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr h₃.le),
        mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr h₄.le)]
    linarith

open Cut

omit [NeZero n] in
lemma internal_le (σ : Profile k n) (S : Finset (Fin n)) (w : Fin n) :
    mass σ S - mass σ (S.erase w) ≤ 1 - cov σ w := by
  rw [Cut.loss,cov]
  conv_rhs => rw [← avg_const (σ := σ) 1,← avg_sub]
  apply TwoOmissions.mono
  intro i
  unfold hit Load.missing
  simp only [mem_compl]
  split_ifs <;> norm_num

theorem thin (hk : k + 2 = n) (lo : 1.406 ≤ L)
    {S : Finset (Fin n)} (bad : Bad σ L S) : ∃ w ∈ S, cov σ w < 0.4965 := by
  obtain ⟨w,hw,X,A,U,D,Z,c,_,hx,ha,hax,hu,hf,hg,h₁,h₂,hh,hm⟩ :=
    Block.account hk (by linarith) bad
  exact ⟨w,hw,lt_of_not_ge fun ht =>
    cert lo ht (internal_le σ S w) hx ha hax hu hf hg h₁ h₂ hh hm⟩

/-- No nonempty collection of high-coverage candidates can send all
its failures internally, regardless of the number of candidates. -/
theorem acyclic (hk : k + 2 = n) (lo : 1.406 ≤ L)
    (S : Finset (Fin n)) : ¬ Bad σ L S := by
  classical
  intro bad
  let B := univ.filter fun T => Bad σ L T
  obtain ⟨U,hU,hmin⟩ := exists_min_image B Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have hu := (mem_filter.mp hU).2
  obtain ⟨c,hc,hcmin⟩ := exists_min_image U (cov σ) hu.1
  obtain ⟨w,hw,ht⟩ := thin hk lo hu
  have hc' := (hcmin w hw).trans_lt ht
  let T := U.filter fun a => a = c ∨ 1 ≤ test σ L a c
  obtain ⟨d,hd,ed⟩ := hu.2 c hc
  have sub : T ⊆ U := filter_subset _ _
  have bt : Bad σ L T := by
    refine ⟨⟨c,mem_filter.mpr ⟨hc,Or.inl rfl⟩⟩,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := hu.2 a (sub ha)
    refine ⟨b,mem_filter.mpr ⟨hb,?_⟩,e⟩
    by_cases h : b = c
    · exact Or.inl h
    right
    rcases (mem_filter.mp ha).2 with rfl|h'
    · exact back (by linarith) e
    exact le_of_not_gt fun hw' => h'.not_gt (propagate hk lo hc'.le (hcmin a (sub ha)) e h hw')
  have he : T = U := eq_of_subset_of_card_le sub
    (hmin T (mem_filter.mpr ⟨mem_univ _,bt⟩))
  have bu : Bad σ L (U.erase c) := by
    refine ⟨⟨d,mem_erase.mpr ⟨(Cycles.ne (by linarith) ed).symm,hd⟩⟩,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := hu.2 a (mem_erase.mp ha).2
    refine ⟨b,mem_erase.mpr ⟨?_,hb⟩,e⟩
    intro h
    subst b
    have hat : a ∈ T := he.symm ▸ (mem_erase.mp ha).2
    exact (weak_edge (by linarith) e).not_ge
      ((mem_filter.mp hat).2.resolve_left (mem_erase.mp ha).1)
  exact (card_erase_lt_of_mem hc).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_univ _,bu⟩))

lemma small (lo : 1.406 ≤ L) (hr : (1 + L) * r = 1) : r < 0.416 := by
  by_contra! h
  nlinarith

omit [NeZero n] in
/-- A low name can absorb at most one weak comparison from a high name. -/
lemma unique_low (hk : k + 2 = n) (lo : 1.406 ≤ L) (hr : (1 + L) * r = 1)
    (hc : cov σ c < r) (ha : r ≤ cov σ a) (hb : r ≤ cov σ b)
    (ea : test σ L a c < 1) (eb : test σ L b c < 1) : a = b := by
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
  have h (w) (e : test σ L w c < 1) : L - (1 + L) * cov σ c < pair σ w c :=
    lt_of_not_ge fun h => e.not_ge (test_low (by linarith) h)
  have ht := hc.trans (small lo hr)
  nlinarith only [hs,h a ea,h b eb,ht,
    mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 1 - cov σ c by linarith)]

/-- Under simultaneous failure every high name has a weak comparison to
a low name. No bound on the length of a path is needed. -/
lemma reaches (hk : k + 2 = n) (lo : 1.406 ≤ L) (hr : (1 + L) * r = 1)
    (bad : ∀ w, ENNReal.ofReal (1 + 2 * L) < worst σ w)
    (ha : r ≤ cov σ a) : ∃ c, cov σ c < r ∧ test σ L a c < 1 := by
  classical
  by_contra! h
  let S := univ.filter fun w => r ≤ cov σ w ∧ ∀ c, cov σ c < r → 1 ≤ test σ L w c
  apply acyclic (σ := σ) hk lo S
  refine ⟨⟨a,mem_filter.mpr ⟨mem_univ _,ha,h⟩⟩,?_⟩
  intro w hw
  obtain ⟨ht,htest⟩ := (mem_filter.mp hw).2
  have hf := bad w
  simp only [worst,lt_iSup_iff] at hf
  obtain ⟨x,hx,⟨b,hb⟩,hv⟩ := hf
  have e : Edge σ L w b :=
    ⟨hr.ge.trans (mul_le_mul_of_nonneg_left ht (by linarith)),x,hx,hb,hv⟩
  have hb' : r ≤ cov σ b :=
    le_of_not_gt fun hc => (weak_edge (by linarith) e).not_ge (htest b hc)
  refine ⟨b,mem_filter.mpr ⟨mem_univ _,hb',?_⟩,e⟩
  intro c hc
  have ne : b ≠ c := fun he => hc.not_ge (he ▸ hb')
  exact le_of_not_gt fun he => (htest c hc).not_gt
    (propagate hk lo (by linarith [small lo hr]) (hc.le.trans ht) e ne he)

/-- A single bound for all sizes. The last two hypotheses are scalar
conditions comparing the average coverage to the cost of a singleton
and of a matched pair. -/
theorem universal (hk : k + 2 = n) (lo : 1.406 ≤ L) (hr : (1 + L) * r = 1)
    (one : n * r ≤ (k : ℝ)) (two : n * (2 - L + r) ≤ 2 * (k : ℝ)) :
    Biased.W k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  by_contra! he
  unfold Biased.W at he
  rw [lt_iSup_iff] at he
  obtain ⟨σ,hσ⟩ := he
  have bad := Simultaneous.beats.mp hσ
  let H := univ.filter fun i => r ≤ cov σ i
  have hi (i : H) : r ≤ cov σ i.val := (mem_filter.mp i.property).2
  choose g hg hw using fun i : H => reaches hk lo hr bad (hi i)
  have inj : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    apply unique_low hk lo hr (hg i) (hi i) (hi j) (hw i)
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
  have bound (i) : cov σ i < r + (if i ∈ H then 2 - L - r else 0) := by
    split
    · next h =>
      let j : H := ⟨i,h⟩
      have hh : L - (1 + L) * cov σ (g j) < pair σ i (g j) :=
        lt_of_not_ge fun h' => (hw j).not_ge (test_low (by linarith) h')
      linarith [terminal (by linarith) hr (hg j),together σ i (g j)]
    · next h =>
      simp only [H,mem_filter,mem_univ,true_and,not_le] at h
      simpa
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ => bound i
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin,ht] at hsum
  rcases le_total 0 (2 - L - r) with pos|neg
  · linarith only [hsum,two,mul_le_mul_of_nonneg_right hc pos]
  · linarith only [hsum,one,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg H.card) neg]

theorem unrestricted (hk : k + 2 = n) (lo : 1.406 ≤ L) (hr : (1 + L) * r = 1)
    (one : n * r ≤ (k : ℝ)) (two : n * (2 - L + r) ≤ 2 * (k : ℝ)) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * L) :=
  (Paper.guarantee_iff (by linarith)).mp
    (Biased.guarantee (by linarith) (universal hk lo hr one two))

theorem uniform (hn : 4 ≤ n) (hk : k + 2 = n) :
    Biased.W k n ≤ ENNReal.ofReal (1 + 2 * Real.sqrt 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl := Real.sqrt_nonneg 2
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (k:ℝ) + 2 = n := by exact_mod_cast hk
  apply universal hk (r := Real.sqrt 2 - 1) (by nlinarith) (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_left (show Real.sqrt 2 ≤ 1.5 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) n)]
  · linarith

theorem beyond_four (hn : 5 ≤ n) (hk : k + 2 = n) :
    Biased.W k n ≤ ENNReal.ofReal 3.812 := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (k:ℝ) + 2 = n := by exact_mod_cast hk
  rw [show (3.812:ℝ) = 1 + 2 * 1.406 by norm_num]
  exact universal hk le_rfl (r := 500 / 1203) (by norm_num) (by linarith) (by linarith)

theorem three : Biased.W 1 3 ≤ ENNReal.ofReal 5 := by
  rw [show (5:ℝ) = 1 + 2 * 2 by norm_num]
  exact universal rfl (by norm_num) (r := 1/3) (by norm_num) (by norm_num) (by norm_num)

open Ballots Simultaneous
namespace Four

def ballot (a b : Fin 4) (hne : a ≠ b) : Report 2 4 :=
  ⟨![a,b], by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hne]⟩

def left := ballot 0 2 (by decide)
def right := ballot 1 3 (by decide)
def both := ballot 2 3 (by decide)

lemma absent {b : Report 2 4} {i : Fin 4} (h₀ : b 0 ≠ i) (h₁ : b 1 ≠ i) (j) :
    ¬ Above b i j := by
  rintro ⟨u,hu,_⟩
  fin_cases u
  · exact h₀ hu
  · exact h₁ hu

lemma missing {w : Fin 4} (b : Report 2 4) (T : ℝ)
    (h : ∀ j, ¬ Above b w j) : loss T (· ≠ w) w b = 1 := by
  simp [PolarLimit.loss,Polar.base,Polar.gain,h]

def core (i j : Fin 4) : Prop :=
  if i.val < 2 then j ≠ i else j = (if i.val = 2 then 0 else 1)

def row (i : Fin 4) := binary (core i)

lemma nn (i j) : 0 ≤ row i j := by
  unfold row binary
  split <;> norm_num

variable {T : ℝ}

lemma margin (lo : 1.2 ≤ L) (sq : L ^ 2 = 2) (ht : 0 ≤ T) (hlt : T < L)
    (i : Fin 4) :
    0 < loss T (core i) i left + loss T (core i) i right +
      (L - 1) * loss T (core i) i both := by
  have last := mul_le_mul_of_nonneg_left (weak ht (core i) i both) (show 0 ≤ L - 1 by linarith)
  have h : 0 < 1 + (1 - T) + (L - 1) * (-T) := by
    nlinarith [mul_pos (show 0 < L by linarith) (sub_pos.mpr hlt)]
  by_cases hr : i.val < 2
  · have eq : core i = (· ≠ i) := by funext j; simp [core,hr]
    rw [eq]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [missing right _ (absent (by decide) (by decide)),
        missing both _ (absent (by decide) (by decide))]
      linarith only [hlt,weak ht (· ≠ 0) 0 left]
    · rw [missing left _ (absent (by decide) (by decide)),
        missing both _ (absent (by decide) (by decide))]
      linarith only [hlt,weak ht (· ≠ 1) 1 right]
  rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
  · have eq : core 2 = (· = 0) := rfl
    rw [eq] at last ⊢
    rw [home T (by decide : (2 : Fin 4) ≠ 0) (by decide) (show left 0 = 0 from rfl)]
    have hh : safe right 2 0 := absent (by decide) (by decide) 0
    linarith only [last,h,full ht (by decide : (2 : Fin 4) ≠ 0) hh]
  · have eq : core 3 = (· = 1) := rfl
    rw [eq] at last ⊢
    rw [home T (by decide : (3 : Fin 4) ≠ 1) (by decide) (show right 0 = 1 from rfl)]
    have hh : safe left 3 1 := absent (by decide) (by decide) 1
    linarith only [last,h,full ht (by decide : (3 : Fin 4) ≠ 1) hh]

lemma election (lo : 1.2 ≤ L) (sq : L ^ 2 = 2) (ht : 0 ≤ T) (hlt : T < L) :
    ∃ σ : Profile 2 4, All σ id row (fun _ => T) := by
  apply (Simultaneous.possible (fun _ => ht) nn).mpr
  rintro ⟨p,hp⟩
  have cost (b : Report 2 4) : ∑ i, p i * loss T (core i) i b ≤ 0 := by
    simpa only [scores,id_eq,row,inversion_binary,suffix_binary,PolarLimit.loss] using hp.2.2 b
  have pos : ∃ i, 0 < p i := by
    by_contra! h
    linarith only [hp.2.1,sum_nonpos (s := univ) fun i _ => h i]
  obtain ⟨i,hi⟩ := pos
  have big := sum_pos' (s := univ)
    (fun j _ => mul_nonneg (hp.1 j) (margin lo sq ht hlt j).le)
    ⟨i,mem_univ _,mul_pos hi (margin lo sq ht hlt i)⟩
  simp_rw [mul_add,mul_left_comm (p _) (L - 1),sum_add_distrib,← mul_sum] at big
  linarith only [big,cost left,cost right,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ L - 1 by linarith) (cost both)]

theorem lower : ENNReal.ofReal (1 + 2 * Real.sqrt 2) ≤ polarW 2 4 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl : 1.2 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  apply approach hl
  intro T ht hlt
  obtain ⟨σ,hσ⟩ := election hl hs ht hlt
  unfold polarW
  apply le_iSup_of_le σ
  apply le_iInf
  intro i
  have h : ENNReal.ofReal (1 + 2 * T) ≤ value σ (binary (core i)) i := (hσ i).le
  by_cases hr : i.val < 2
  · have eq : core i = (· ≠ i) := by funext j; simp [core,hr]
    rw [eq] at h
    exact h.trans ((le_iSup (fun c => value σ (binary (· ≠ c)) i) i).trans le_sup_right)
  · let d : Fin 4 := if i.val = 2 then 0 else 1
    have eq : core i = (· = d) := by funext j; simp [core,hr,d]
    rw [eq] at h
    exact h.trans ((le_iSup (fun c => value σ (binary (· = c)) i) d).trans le_sup_left)

end Four

theorem exact_four :
    polarW 2 4 = ENNReal.ofReal (1 + 2 * Real.sqrt 2) ∧
    Biased.W 2 4 = ENNReal.ofReal (1 + 2 * Real.sqrt 2) ∧
    Paper.W 2 4 = ENNReal.ofReal (1 + 2 * Real.sqrt 2) := by
  have h : polarW 2 4 ≤ Biased.W 2 4 :=
    (polar_le_binary (by decide)).trans
      ((binary_le_mixed (r := 0)).trans mixed_le_biased)
  have hu : Biased.W 2 4 ≤ ENNReal.ofReal (1 + 2 * Real.sqrt 2) := uniform le_rfl rfl
  rw [← Biased.global_eq]
  exact ⟨le_antisymm (h.trans hu) Four.lower,
    le_antisymm hu (Four.lower.trans h),le_antisymm hu (Four.lower.trans h)⟩

/-- The optimal common constant over all positive ballot lengths at
least two, for elections with exactly two omissions. -/
theorem sharp :
    (⨆ j : ℕ, Paper.W (j + 2) (j + 4)) = ENNReal.ofReal (1 + 2 * Real.sqrt 2) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    rw [← Biased.global_eq]
    exact uniform (by omega) (by omega)
  · exact exact_four.2.2.ge.trans (le_iSup (fun j : ℕ => Paper.W (j + 2) (j + 4)) 0)

/-- Invert the two scalar conditions of the universal theorem. -/
def rate (n : ℕ) : ℝ :=
  let u := 4 / (n : ℝ)
  max 1.406 (max (2 / ((n : ℝ) - 2)) ((u - 1 + Real.sqrt ((u + 1)^2 + 4)) / 2))

/-- One expression for all positive ballot lengths with two omissions. -/
theorem formula (hn : 3 ≤ n) (hk : k + 2 = n) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * rate n) := by
  let u := 4 / (n : ℝ)
  let y := rate n
  have hy : y = max 1.406 (max (2 / ((n : ℝ) - 2)) ((u - 1 + Real.sqrt ((u + 1)^2 + 4)) / 2)) :=
    rfl
  have lo : 1.406 ≤ y := hy.symm ▸ le_max_left _ _
  have h₁ : 2 / ((n : ℝ) - 2) ≤ y := by rw [hy]; exact le_max_of_le_right (le_max_left _ _)
  have h₂ : (u - 1 + Real.sqrt ((u + 1)^2 + 4)) / 2 ≤ y := by
    rw [hy]; exact le_max_of_le_right (le_max_right _ _)
  have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) = k + 2 := by exact_mod_cast hk.symm
  have he : (n : ℝ) * u = 4 := mul_div_cancel₀ _ (by positivity)
  have hd : 0 < 1 + y := by linarith
  have hq : u * (1 + y) ≤ y^2 + y - 1 := by
    have hs : Real.sqrt ((u + 1)^2 + 4) ≤ 2*y - u + 1 := by linarith
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (by positivity)] at hh
    linarith
  apply unrestricted hk lo (r := 1 / (1 + y)) (mul_div_cancel₀ _ hd.ne')
  · rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith [(div_le_iff₀ (by linarith : (0:ℝ) < n - 2)).mp h₁,
      congrArg (fun x : ℝ => x * y) h]
  · apply le_of_mul_le_mul_right _ hd
    have hh := mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ n)
    rw [← mul_assoc,he] at hh
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ hd.ne']
    linarith [congrArg (fun x : ℝ => x * y) h]

end TopKVoting.AllSizes
