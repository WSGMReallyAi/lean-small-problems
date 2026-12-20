module

public import LeanSmallProblems.TopKVoting.TwoOmissions

/-!
# Arbitrary sets of cores with two omissions

An intermediate family between polar and unrestricted biased metrics.
Each ballot on which there is no inversion places the core set first,
provided the set is small enough. The proof uses this property for
different core sets on the same profile.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.TwoOmissions
open Paper Linear Polar PolarLimit

variable {k n : ℕ} {L r : ℝ}

/-- All two-level tests, with a nonempty core set. -/
def binaryW (k n : ℕ) :=
  ⨆ σ : Profile k n, ⨅ w, ⨆ (S : Finset (Fin n)) (_ : S.Nonempty), Polar.value σ (· ∈ S) w

variable (σ : Profile k n)

def share (g : σ.voters → ℝ) := (∑ i, g i) / Fintype.card σ.voters

lemma mono {g h : σ.voters → ℝ} (H : ∀ i, g i ≤ h i) : share σ g ≤ share σ h :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => H i) (by positivity)

def cov (w : Fin n) := share σ (hit (listed σ.report) w)
def pair (a b : Fin n) := Twelve.missed σ.report a b / Fintype.card σ.voters
def pref (S : Finset (Fin n)) := share σ fun i => 1 - base (σ.report i) (· ∈ S)
def lossAt (S : Finset (Fin n)) (w : Fin n) :=
  share σ fun i => 1 - gain (σ.report i) (· ∈ S) w

lemma inv_of_above {b : Fin k ↪ Fin n} {S : Finset (Fin n)} {u v : Fin n}
    (h : Above b u v) (hu : u ∉ S) (hv : v ∈ S) : base b (· ∈ S) = 1 :=
  ite_eq_left ⟨u,v,h,hu,hv⟩

lemma listed_core {S : Finset (Fin n)} (small : S.card < k)
    {i : σ.voters} (hi : base (σ.report i) (· ∈ S) ≠ 1) {a : Fin n} (ha : a ∈ S) :
    a ∈ listed σ.report i := by
  by_contra hn
  have h : ¬ listed σ.report i ⊆ S := by
    intro hs
    have hh := card_le_card hs
    simp [listed] at hh
    omega
  obtain ⟨c,hc,hc'⟩ := not_subset.mp h
  obtain ⟨j,_,rfl⟩ := mem_map.mp hc
  exact hi (inv_of_above (above_of_missing j hn) hc' ha)

lemma prefix_coverage {S : Finset (Fin n)} (small : S.card < k) {a : Fin n} (ha : a ∈ S) :
    pref σ S ≤ cov σ a := by
  apply mono
  intro i
  by_cases hb : base (σ.report i) (· ∈ S) = 1
  · rw [hb, hit]; split <;> norm_num
  rw [hit, ite_eq_left (listed_core σ small hb ha)]
  linarith [base_nonneg (σ.report i) (· ∈ S)]

lemma prefix_loss {A B : Finset (Fin n)} (small : A.card < k) {a : Fin n}
    (ha : a ∈ A) (hout : ¬ B ⊆ A) : pref σ A ≤ lossAt σ B a := by
  classical
  obtain ⟨b,hb,hn⟩ := not_subset.mp hout
  apply mono
  intro i
  by_cases hi : base (σ.report i) (· ∈ A) = 1
  · rw [hi, gain]; split <;> norm_num
  obtain ⟨j,_,hj⟩ := mem_map.mp (listed_core σ small hi ha)
  have hab : Above (σ.report i) a b := by
    subst a
    by_cases hh : ∃ l, σ.report i l = b
    · obtain ⟨l,rfl⟩ := hh
      refine ⟨j,rfl,Or.inl ⟨l,rfl,?_⟩⟩
      rcases lt_trichotomy j l with h|h|h
      · exact h
      · exact (hn (h ▸ ha)).elim
      · exact (hi (inv_of_above ⟨l,rfl,Or.inl ⟨j,rfl,h⟩⟩ hn ha)).elim
    · exact ⟨j,rfl,Or.inr hh⟩
  rw [gain, ite_eq_left ⟨b,hb,Or.inr hab⟩]
  linarith [base_nonneg (σ.report i) (· ∈ A)]

lemma loss_bounds {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) (w : Fin n) :
    cov σ w - cov σ a ≤ lossAt σ A w ∧
    1 - cov σ a - lossAt σ A w ≤ pair σ w a := by
  classical
  have h : ahead σ.report w a / Fintype.card σ.voters ≤ lossAt σ A w := by
    apply mono
    intro i
    split
    next he => rw [gain, ite_eq_left ⟨a,ha,Or.inr he⟩]; norm_num
    next => rw [gain]; split <;> norm_num
  have hm : votes (listed σ.report) w - votes (listed σ.report) a ≤ ahead σ.report w a := by
    unfold votes ahead
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    by_cases hh : w ∈ listed σ.report i ∧ a ∉ listed σ.report i
    · obtain ⟨j,_,hj⟩ := mem_map.mp hh.1
      have he : Above (σ.report i) w a := hj ▸ above_of_missing j hh.2
      simp [hit,he,hh.1,hh.2]
    · unfold hit; split_ifs <;> norm_num; tauto
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  constructor
  · apply le_trans _ h
    unfold cov share
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hm hp.le
  · have hj := div_le_div_of_nonneg_right (Twelve.joint_lower σ.report w a) hp.le
    rw [sub_div, sub_div, div_self hp.ne'] at hj
    unfold pair cov share
    unfold votes at hj
    linarith

structure Attack (L : ℝ) (w : Fin n) (A : Finset (Fin n)) : Prop where
  ne : A.Nonempty
  out : w ∉ A
  small : A.card < k
  fails : lossAt σ A w < step L (pref σ A)

lemma attack (hL : 1 ≤ L) (hr : (1 + L) * r = 1) (w : Fin n)
    (hw : r ≤ cov σ w) {A : Finset (Fin n)} (ha : A.Nonempty)
    (hf : ¬ Polar.value σ (· ∈ A) w ≤ ENNReal.ofReal (1 + 2 * L)) :
    Attack σ L w A := by
  classical
  have hout : w ∉ A := fun h => hf (Omissions.core (by linarith) σ h)
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have fail : lossAt σ A w < step L (pref σ A) := by
    by_contra! hn
    apply hf
    apply Omissions.enough (by linarith)
    simp only [lossAt,pref,share,step,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      mul_one] at hn
    field_simp at hn
    linarith
  refine ⟨ha,hout,?_,fail⟩
  by_contra! hbig
  have hh : cov σ w ≤ lossAt σ A w ∧ pref σ A ≤ 1 - cov σ w := by
    have point (i : σ.voters) : hit (listed σ.report) w i ≤ 1 - gain (σ.report i) (· ∈ A) w ∧
        hit (listed σ.report) w i ≤ base (σ.report i) (· ∈ A) := by
      by_cases hi : w ∈ listed σ.report i
      · have ns : ¬ A ⊆ listed σ.report i := by
          intro h
          have hc := card_lt_card (show A ⊂ listed σ.report i from
            ⟨h,fun h' => hout (h' hi)⟩)
          simp [listed] at hc
          omega
        obtain ⟨a,h,hm⟩ := not_subset.mp ns
        obtain ⟨j,_,hj⟩ := mem_map.mp hi
        have he : Above (σ.report i) w a := hj ▸ above_of_missing j hm
        rw [hit, ite_eq_left hi, gain, ite_eq_left ⟨a,h,Or.inr he⟩, inv_of_above he hout h]
        norm_num
      · rw [hit, ite_eq_right hi, gain]
        exact ⟨by split <;> norm_num,base_nonneg _ _⟩
    refine ⟨mono σ (fun i => (point i).1),?_⟩
    have aux : cov σ w ≤ share σ (fun i => base (σ.report i) (· ∈ A)) :=
      mono σ (fun i => (point i).2)
    simp only [pref,share,sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,mul_one,
      sub_div,div_self hp.ne'] at aux ⊢
    linarith
  have h1 := step_lt hL hh.2
  unfold step at h1 fail
  nlinarith [hh.1]

lemma pref_one (S : Finset (Fin n)) : pref σ S ≤ 1 := by
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have h : pref σ S ≤ share σ (fun _ => 1) :=
    mono σ fun i => sub_le_self _ (base_nonneg _ _)
  simpa [share,hp.ne'] using h

lemma escape (hL : 1 ≤ L) (A : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (hne : S.Nonempty) (active : ∀ a ∈ S, Attack σ L a (A a)) :
    ∃ a ∈ S, ¬ A a ⊆ S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra! closed
    obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun b => pref σ (A b)) hne
    have aa := active a ha
    obtain ⟨b,hb,hout⟩ := ih (A a) ⟨closed a ha,fun h => aa.out (h ha)⟩ aa.ne
      (fun b hb => active b (closed a ha hb))
    have h := closed a ha hb
    have h₁ := prefix_loss σ aa.small hb hout
    have h₂ := (active b h).fails
    have h₃ := hmax b h
    unfold step at h₂
    linarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr (pref_one σ (A b)))]

/-- A singleton can also carry a charge based on coverage instead of plurality. -/
def Test (L r : ℝ) (w : Fin n) (A : Finset (Fin n)) :=
  Attack σ L w A ∨ ∃ d, A = {d} ∧ cov σ d < r ∧ lossAt σ A w < step L (cov σ d)

lemma regular {w : Fin n} {A : Finset (Fin n)} (h : Test σ L r w A)
    (ha : ∀ a ∈ A, r ≤ cov σ a) : Attack σ L w A := by
  rcases h with h|⟨d,rfl,hd,_⟩
  · exact h
  · exact (hd.not_ge (ha d (mem_singleton_self d))).elim

lemma charge {w d : Fin n} {A : Finset (Fin n)} (hL : 1 ≤ L)
    (h : Test σ L r w A) (hd : d ∈ A) : lossAt σ A w < step L (cov σ d) := by
  rcases h with h|⟨c,rfl,_,hc⟩
  · exact h.fails.trans_le (step_lt hL (prefix_coverage σ h.small hd))
  · rw [mem_singleton.mp hd]
    exact hc

lemma root_in_core (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) (A : Fin n → Finset (Fin n))
    (active : ∀ w, r ≤ cov σ w → Test σ L r w (A w))
    (cap : ∀ c, ∑ w ∈ univ.erase c, pair σ w c = 1 - cov σ c)
    (w : Fin n) (hw : r ≤ cov σ w) : ∃ d ∈ A w, cov σ d < r := by
  classical
  have hL : 1 ≤ L := by linarith
  let T := univ.filter fun i => r ≤ cov σ i ∧ ∀ a ∈ A i, r ≤ cov σ a
  by_contra! h
  obtain ⟨u,hu,hmax⟩ := exists_max_image T (fun i => pref σ (A i))
    ⟨w,mem_filter.mpr ⟨mem_univ _,hw,h⟩⟩
  obtain ⟨hut,huA⟩ := (mem_filter.mp hu).2
  have au := regular σ (active u hut) huA
  obtain ⟨b,hb,hout⟩ : ∃ b ∈ A u, ¬ A b ⊆ A u := by
    by_contra! hclosed
    obtain ⟨b,hb,hout⟩ := escape σ hL A (A u) au.ne fun a ha =>
      regular σ (active a (huA a ha)) fun j hj => huA j (hclosed a ha hj)
    exact hout (hclosed b hb)
  have ab := active b (huA b hb)
  have hpre := prefix_loss σ au.small hb hout
  have hd : ∃ d ∈ A b, cov σ d < r := by
    by_contra! hn
    have h₂ := hmax b (mem_filter.mpr ⟨mem_univ _,huA b hb,hn⟩)
    have h₁ := (regular σ ab hn).fails
    unfold step at h₁
    linarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr (pref_one σ (A b)))]
  obtain ⟨d,hd,hd'⟩ := hd
  have hf := charge σ hL ab hd
  have h₁ := hpre.trans_lt hf
  have h₂ := step_lt hL hd'.le
  have h₃ := step_lt hL (h₁.le.trans h₂)
  have sub : ({u,d} : Finset _) ⊆ univ.erase b := by
    apply insert_subset_iff.mpr
    exact ⟨mem_erase.mpr ⟨fun e => au.out (e.symm ▸ hb),mem_univ _⟩,
      singleton_subset_iff.mpr (mem_erase.mpr ⟨fun e => hd'.not_ge (e.symm ▸ huA b hb),mem_univ _⟩)⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => pair σ i b) sub (by
    intro i _ _
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro j _
    unfold hit; split_ifs <;> norm_num)
  have sym : pair σ d b = pair σ b d := by unfold pair Twelve.missed; simp only [mul_comm]
  rw [sum_pair (show u ≠ d from fun e => hd'.not_ge (e ▸ hut)),cap,sym] at hs
  obtain ⟨_,_,hu',hv⟩ := parameters lo hi he hr
  linarith only [hs,hu',hv,h₂,h₃,hd',au.fails,hf,
    (loss_bounds σ hb u).2,(loss_bounds σ hd b).2]

lemma pair_pos (a b : Fin n) : 0 ≤ pair σ a b := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  unfold hit; split_ifs <;> norm_num

theorem no_tests [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1)
    (hb : ∀ w, ∃ A, r ≤ cov σ w → Test σ L r w A) : False := by
  classical
  choose A ha using hb
  let p := fun w => if cov σ w < r then cov σ w else 0
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have ht (w) : 0 ≤ cov σ w := by
    apply div_nonneg _ hp.le
    apply sum_nonneg
    intro i _
    unfold hit; split <;> norm_num
  have cap (c) : ∑ w ∈ univ.erase c, pair σ w c = 1 - cov σ c := by
    unfold pair cov share
    rw [← sum_div, Omissions.joint_all σ.report hkn]
    norm_num [sub_div, hp.ne',votes]
  refine obstruction hn lo hi he hr p (cov σ) (pair σ) ?_ ?_ ?_ (pair_pos σ) ?_ cap ?_
  · intro w; unfold p; split <;> simp [ht]
  · intro w; unfold p; split <;> simp [ht]
  · change (∑ w, votes (listed σ.report) w / (Fintype.card σ.voters : ℝ)) = _
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hp.ne']
    have he' : (k : ℝ) + 2 = n := by exact_mod_cast hkn
    linarith
  · intro w c; unfold pair Twelve.missed; simp only [mul_comm]
  intro w hw
  obtain ⟨d,hd,hdt⟩ := root_in_core σ lo hi he hr A ha cap w hw
  have aw := ha w hw
  have h₁ := charge σ (by linarith) aw hd
  have h₂ : 0 ≤ lossAt σ (A w) w := by
    apply div_nonneg _ hp.le
    apply sum_nonneg
    intro i _
    unfold gain
    split <;> norm_num
  obtain ⟨h₃,h₄⟩ := loss_bounds σ hd w
  refine ⟨d,?_⟩
  simp only [p,ite_eq_right (not_lt.mpr hw),ite_eq_left hdt]
  have hr' := (parameters lo hi he hr).2.1
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  unfold step at h₁
  nlinarith

theorem polar_le_binary [NeZero n] (hn : 2 ≤ n) :
    Biased.polarW k n ≤ binaryW k n := by
  classical
  rw [Biased.polar_eq]
  apply iSup_mono
  intro σ
  apply iInf_mono
  intro w
  apply sup_le <;> apply iSup_le <;> intro c
  · apply le_iSup_of_le ({c} : Finset (Fin n))
    apply le_iSup_of_le (singleton_nonempty c)
    simp
  · apply le_iSup_of_le (univ.erase c)
    have h : (univ.erase c).Nonempty := by
      apply card_pos.mp
      simp
      omega
    apply le_iSup_of_le h
    simp

section RealRadii
open Biased
variable [NeZero n] {x : Fin n → ℝ} {c w : Fin n}

lemma inversion_ge {b : Fin k ↪ Fin n} {u v : Fin n} (h : Above b u v) :
    x u - x v ≤ inversion b x := by
  classical
  apply le_max_of_le_right
  apply le_sup'_of_le _ (mem_univ (u,v))
  simp [h]

omit [NeZero n] in
open Classical in
lemma suffix_le {b : Fin k ↪ Fin n} {a : Fin n} (h : w = a ∨ Above b w a) :
    suffix b x w ≤ x a :=
  inf'_le _ (mem_filter.mpr ⟨mem_univ a,h⟩)

lemma suffix_gap (b : Fin k ↪ Fin n) :
    x w - suffix b x w ≤ inversion b x := by
  classical
  obtain ⟨a,ha,he⟩ := exists_mem_eq_inf' (s := univ.filter fun a => w = a ∨ Above b w a)
    ⟨w,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩ x
  unfold suffix
  rw [he]
  rcases (mem_filter.mp ha).2 with rfl|h
  · rw [sub_self]; exact le_max_left _ _
  · exact inversion_ge h

/-- A ballot omitting a zero pays for the suffix on every ballot listing w. -/
lemma pay {i j : σ.voters} (hi : w ∈ listed σ.report i)
    (hj : c ∉ listed σ.report j) (hc : x c = 0) :
    suffix (σ.report i) x w ≤ inversion (σ.report j) x := by
  have ns : ¬ listed σ.report j ⊆ (listed σ.report i).erase w := by
    intro h
    have ht := (card_le_card h).trans_lt (card_erase_lt_of_mem hi)
    simp [listed] at ht
  obtain ⟨a,ha,ha'⟩ := not_subset.mp ns
  have hs : w = a ∨ Above (σ.report i) w a := by
    by_cases he : w = a
    · exact Or.inl he
    obtain ⟨l,_,rfl⟩ := mem_map.mp hi
    exact Or.inr (above_of_missing l (fun h => ha' (mem_erase.mpr ⟨Ne.symm he,h⟩)))
  obtain ⟨l,_,rfl⟩ := mem_map.mp ha
  have hd := inversion_ge (x := x) (above_of_missing l hj)
  rw [hc,sub_zero] at hd
  exact (suffix_le hs).trans hd

/-- No restriction on the number of omissions or the number of radius levels. -/
theorem real_test (hL : 1 ≤ L) (hr : (1 + L) * r = 1)
    (hw : r ≤ cov σ w) (hx : ∀ a, 0 ≤ x a) (hc : x c = 0)
    (h : step L (cov σ c) ≤ lossAt σ {c} w) :
    Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  let g (i : σ.voters) := if w ∈ listed σ.report i then suffix (σ.report i) x w else 0
  obtain ⟨j,_,hj⟩ := exists_max_image univ g univ_nonempty
  let M := g j
  have hs (i) : 0 ≤ suffix (σ.report i) x w := le_inf' _ _ fun a _ => hx a
  have hd (i) : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  have hm : 0 ≤ M := by
    unfold M g
    split
    · exact hs _
    · exact le_rfl
  have hm' : M ≤ x w := by
    unfold M g; split
    · exact suffix_le (Or.inl rfl)
    · exact hx _
  have point (i : σ.voters) :
      suffix (σ.report i) x w - L * inversion (σ.report i) x ≤
      (x w - M) * (1 - (1 + L) * hit (listed σ.report) w i) +
      M * (gain (σ.report i) (· ∈ ({c} : Finset _)) w - L * (1 - hit (listed σ.report) c i)) := by
    have h₁ : suffix (σ.report i) x w ≤
        (x w - M) * (1 - hit (listed σ.report) w i) +
        M * gain (σ.report i) (· ∈ ({c} : Finset _)) w := by
      rw [gain]
      split
      next he =>
        obtain ⟨a,ha,hw'⟩ := he
        have hz := suffix_le (x := x) hw'
        rw [mem_singleton.mp ha,hc] at hz
        unfold hit; split <;> linarith
      next =>
        rw [hit]; split
        next hi =>
          have hh := hj i (mem_univ _)
          change g i ≤ M at hh
          rw [show g i = suffix (σ.report i) x w from ite_eq_left hi] at hh
          linarith
        next => linarith [suffix_le (b := σ.report i) (x := x) (w := w) (Or.inl rfl)]
    have h₂ : (x w - M) * hit (listed σ.report) w i +
        M * (1 - hit (listed σ.report) c i) ≤ inversion (σ.report i) x := by
      by_cases hi : w ∈ listed σ.report i
      · obtain ⟨l,_,hl⟩ := mem_map.mp hi
        rw [hit,ite_eq_left hi,hit]
        split
        · have hh := hj i (mem_univ _)
          change g i ≤ M at hh
          rw [show g i = suffix (σ.report i) x w from ite_eq_left hi] at hh
          linarith [suffix_gap (σ.report i) (x := x) (w := w)]
        next hn =>
          have he : Above (σ.report i) w c := hl ▸ above_of_missing l hn
          linarith [inversion_ge (x := x) he]
      rw [hit,ite_eq_right hi,hit]
      split
      · linarith [hd i]
      next hn =>
        have hp : M ≤ inversion (σ.report i) x := by
          unfold M g; split
          next hj => exact pay σ hj hn hc
          next => exact hd i
        linarith
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ L by linarith)]
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have h₃ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hw) (show 0 ≤ 1 + L by linarith)
  rw [← mul_assoc,hr,one_mul] at h₃
  simp only [step,cov,lossAt,share,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  field_simp at h
  have hall := sum_le_sum (s := univ) fun i _ => point i
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at hall
  apply (ratio_le (sum_nonneg fun i _ => add_nonneg (hd i)
    (mul_nonneg (by norm_num) (hs i))) (sum_nonneg fun i _ => hd i) (by linarith :
      1 ≤ 1 + 2 * L)).mpr
  rw [sum_add_distrib, ← mul_sum]
  linarith only [hall,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hm'),
    mul_le_mul_of_nonneg_left h hm]

/-- Two ordered drops on a common ballot. After clipping at the winner,
neither interval contains the other, and the higher source does not
precede the lower target. -/
def Cross (w : Fin n) (x : Fin n → ℝ) : Prop :=
  ∃ i a b c d, Above (σ.report i) a b ∧ Above (σ.report i) c d ∧
    ¬ Above (σ.report i) c b ∧ x b < x a ∧ x b < x d ∧ x a < x c ∧ x d < x c ∧
      x a < x w ∧ x d < x w

omit [NeZero n] in
lemma cross_mono {y : Fin n → ℝ} (h : ∀ a b, y a < y b → x a < x b)
    (hy : Cross σ w y) : Cross σ w x := by
  obtain ⟨i,a,b,c,d,ha,hc,hn,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hy
  exact ⟨i,a,b,c,d,ha,hc,hn,h _ _ h₁,h _ _ h₂,h _ _ h₃,h _ _ h₄,h _ _ h₅,h _ _ h₆⟩

lemma peel (hx : ∀ a, 0 ≤ x a) (hn : ¬ Cross σ w x) (cap : ∀ b, x b ≤ x w)
    {t : ℝ} (ht : 0 < t) (low : ∀ a, 0 < x a → t ≤ x a) (hw : t ≤ x w)
    (i : σ.voters) :
    let y := fun a => max 0 (x a - t)
    t * base (σ.report i) (fun a => x a = 0) +
      min (y w) (inversion (σ.report i) y) ≤ min (x w) (inversion (σ.report i) x) := by
  classical
  intro y
  have hD : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  have inv (u v) (hu : Above (σ.report i) u v) :
      x u - x v ≤ inversion (σ.report i) x := inversion_ge hu
  have hY : y w = x w - t := max_eq_right (by linarith)
  rw [base]
  split
  next h =>
    obtain ⟨a,b,ha,he,hb⟩ := h
    have hap := lt_of_le_of_ne (hx a) (Ne.symm he)
    have hat := low a hap
    have hab := inv a b ha
    have hmin := min_le_left (y w) (inversion (σ.report i) y)
    apply le_min (by linarith)
    by_contra! hh
    have hj := min_le_right (y w) (inversion (σ.report i) y)
    have hbad : inversion (σ.report i) y ≤ inversion (σ.report i) x - t := by
      apply max_le (by linarith)
      apply sup'_le
      rintro ⟨c,d⟩ _
      change (if Above (σ.report i) c d then y c - y d else (0 : ℝ)) ≤ _
      split
      next hc =>
        by_contra! hlarge
        have hcd := inv c d hc
        have hc' : x c - t - y d > inversion (σ.report i) x - t := by
          unfold y at hlarge ⊢
          rcases max_choice (0:ℝ) (x c - t) with h|h
          · rw [h] at hlarge
            linarith [le_max_left (0:ℝ) (x d - t)]
          · rwa [h] at hlarge
        have hd0 : 0 ≤ y d := le_max_left _ _
        have hcap := cap c
        have hdt : x d - t ≤ y d := le_max_right _ _
        apply hn
        refine ⟨i,a,b,c,d,ha,hc,?_,by linarith,by linarith,by linarith,
          by linarith,by linarith,by linarith⟩
        intro he'
        linarith [inv c b he']
      next => linarith
    linarith
  next =>
    rw [mul_zero,zero_add]
    apply min_le_min (by linarith)
    apply max_le hD
    apply sup'_le
    rintro ⟨c,d⟩ _
    split
    next hc =>
      have hh := inv c d hc
      change y c - y d ≤ _
      unfold y
      rw [sub_le_iff_le_add]
      apply max_le <;> linarith [le_max_left (0:ℝ) (x d - t),le_max_right (0:ℝ) (x d - t)]
    next => exact hD

lemma layer_bound (hL : 0 ≤ L)
    (hbin : ∀ A : Finset (Fin n), A.Nonempty →
      Polar.value σ (· ∈ A) w ≤ ENNReal.ofReal (1 + 2 * L))
    (hx : ∀ a, 0 ≤ x a) (hz : ∃ c, x c = 0) (hn : ¬ Cross σ w x) (cap : ∀ b, x b ≤ x w) :
    ∑ i, suffix (σ.report i) x w ≤
      L * ∑ i, min (x w) (inversion (σ.report i) x) := by
  classical
  let P (v : Fin n → ℝ) := univ.filter fun a => 0 < v a
  induction h : P x using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hw : 0 < x w
    · have hws : w ∈ S := h ▸ mem_filter.mpr ⟨mem_univ _,hw⟩
      obtain ⟨a,ha,hmin⟩ := exists_min_image S x ⟨w,hws⟩
      let t := x a
      have ht : 0 < t := (mem_filter.mp (h.symm ▸ ha : a ∈ P x)).2
      have low (b) (hb : 0 < x b) : t ≤ x b := hmin b (h ▸ mem_filter.mpr ⟨mem_univ _,hb⟩)
      let y := fun b => max 0 (x b - t)
      have hsub : P y ⊂ S := by
        refine ⟨?_,fun he => ?_⟩
        · intro b hb
          have hh : 0 < max 0 (x b - t) := (mem_filter.mp hb).2
          rw [← h]
          exact mem_filter.mpr ⟨mem_univ _,by cases lt_max_iff.mp hh <;> linarith⟩
        · have hh : 0 < max 0 (x a - t) := (mem_filter.mp (he ha)).2
          simp [t] at hh
      have hny : ¬ Cross σ w y := by
        refine mt (cross_mono σ (x := x) (y := y) ?_) hn
        intro b c hbc
        by_contra! he
        exact hbc.not_ge (max_le_max le_rfl (by linarith))
      have hy := ih (P y) hsub (x := y) (fun b => le_max_left _ _)
        ⟨a,by simp [y,t]⟩ hny (fun b => max_le_max le_rfl (sub_le_sub (cap b) le_rfl)) rfl
      let Z := fun b => x b = 0
      have hZ : Polar.value σ Z w ≤ ENNReal.ofReal (1 + 2 * L) := by
        obtain ⟨c,hc⟩ := hz
        simpa [Z] using hbin (univ.filter Z) ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
      have hb := (ratio_le (sum_nonneg fun i _ => add_nonneg (base_nonneg (σ.report i) Z)
        (mul_nonneg (by norm_num) (gain_nonneg (σ.report i) Z w)))
        (sum_nonneg fun i _ => base_nonneg _ _) (by linarith : 1 ≤ 1 + 2 * L)).mp hZ
      rw [sum_add_distrib, ← mul_sum] at hb
      have hg (i : σ.voters) : suffix (σ.report i) x w ≤
          t * gain (σ.report i) Z w + suffix (σ.report i) y w := by
        rw [gain]
        split
        next he =>
          obtain ⟨c,hc,hc'⟩ := he
          have h0 : 0 ≤ suffix (σ.report i) y w := le_inf' _ _ fun b _ => le_max_left _ _
          change x c = 0 at hc
          linarith [suffix_le (x := x) hc']
        next he =>
          rw [mul_one,← sub_le_iff_le_add']
          apply le_inf'
          intro c hc
          have hc' := (mem_filter.mp hc).2
          exact le_trans (sub_le_sub (suffix_le (x := x) hc') (le_refl t)) (le_max_right _ _)
      have hs := sum_le_sum (s := univ) fun i _ => hg i
      have hd := sum_le_sum (s := univ) fun i _ => peel σ hx hn cap ht low (low w hw) i
      simp only [sum_add_distrib, ← mul_sum] at hs hd
      change t * (∑ i, base (σ.report i) Z) + (∑ i, min (y w) (inversion (σ.report i) y)) ≤ _ at hd
      linarith only [hs,hy,mul_le_mul_of_nonneg_left hb ht.le,mul_le_mul_of_nonneg_left hd hL]
    · have hh := sum_le_sum (s := univ) fun i _ =>
        show suffix (σ.report i) x w ≤ 0 from (suffix_le (Or.inl rfl)).trans (not_lt.mp hw)
      rw [sum_const_zero] at hh
      exact hh.trans (mul_nonneg hL (sum_nonneg fun i _ => le_min (hx w) (le_max_left _ _)))

/-- Layer reduction, including radii above the winner's radius. -/
theorem no_cross (hL : 0 ≤ L)
    (hbin : ∀ A : Finset (Fin n), A.Nonempty →
      Polar.value σ (· ∈ A) w ≤ ENNReal.ofReal (1 + 2 * L))
    (hx : ∀ a, 0 ≤ x a) (hz : ∃ c, x c = 0) (hn : ¬ Cross σ w x) :
    Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  let y b := min (x b) (x w)
  have hy : ∀ a, 0 ≤ y a := fun a => le_min (hx a) (hx w)
  have hm : ¬ Cross σ w y := by
    refine mt (cross_mono σ ?_) hn
    intro a b hab
    by_contra! h
    exact hab.not_ge (min_le_min h le_rfl)
  obtain ⟨c,hc⟩ := hz
  have hb := layer_bound σ hL hbin hy ⟨c,by simp [y,hc,hx w]⟩ hm
    (fun b => by simp [y])
  have hg (i) : suffix (σ.report i) x w ≤ suffix (σ.report i) y w := by
    apply le_inf'
    intro a ha
    exact le_min (suffix_le (mem_filter.mp ha).2) (suffix_le (Or.inl rfl))
  have hd (i) : min (y w) (inversion (σ.report i) y) ≤ inversion (σ.report i) x := by
    apply min_le_of_right_le
    have h0 : 0 ≤ inversion (σ.report i) x := le_max_left _ _
    apply max_le h0
    apply sup'_le
    rintro ⟨a,b⟩ _
    split
    next h =>
      change y a - y b ≤ _
      have he := inversion_ge (x := x) h
      unfold y
      rcases min_choice (x b) (x w) with h'|h' <;> rw [h'] <;>
        linarith [min_le_left (x a) (x w),min_le_right (x a) (x w)]
    next => exact h0
  have h₁ (i) : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  have h₂ (i) : 0 ≤ suffix (σ.report i) x w := le_inf' _ _ fun a _ => hx a
  apply (ratio_le (sum_nonneg fun i _ => add_nonneg (h₁ i)
    (mul_nonneg (by norm_num) (h₂ i))) (sum_nonneg fun i _ => h₁ i)
    (by linarith : 1 ≤ 1 + 2 * L)).mpr
  rw [sum_add_distrib, ← mul_sum]
  have he := (sum_le_sum (s := univ) fun i _ => hg i).trans
    (hb.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hd i) hL))
  linarith only [he]

omit [NeZero n] in
lemma two_middle (hx : ∀ a, 0 ≤ x a) (h : Cross σ w x) :
    ∃ a d, a ≠ d ∧ 0 < x a ∧ x a < x w ∧ 0 < x d ∧ x d < x w := by
  obtain ⟨i,a,b,c,d,ha,hc,hn,h₁,h₂,_,_,h₃,h₄⟩ := h
  refine ⟨a,d,?_,(hx b).trans_lt h₁,h₃,(hx b).trans_lt h₂,h₄⟩
  rintro rfl
  apply hn
  obtain ⟨j,hj,ha⟩ := ha
  obtain ⟨l,hl,hc⟩ := hc
  refine ⟨l,hl,?_⟩
  rcases hc with ⟨m,hm,hm'⟩|hm
  · have he := (σ.report i).injective (hm.trans hj.symm)
    subst m
    rcases ha with ⟨p,hp,hp'⟩|hp
    · exact Or.inl ⟨p,hp,hm'.trans hp'⟩
    · exact Or.inr hp
  · exact (hm ⟨j,hj⟩).elim

end RealRadii

/-- The same winner handles all binary tests and all real tests with a
zero of low coverage. The latter tests can have arbitrarily many levels. -/
theorem simultaneous [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) :
    ∃ w, r ≤ cov σ w ∧
      (∀ A : Finset (Fin n), A.Nonempty →
        Polar.value σ (· ∈ A) w ≤ ENNReal.ofReal (1 + 2 * L)) ∧
      (∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∃ c, x c = 0 ∧ cov σ c < r) →
        Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * L)) := by
  classical
  have hL : 1 ≤ L := by linarith
  obtain ⟨w,h⟩ : ∃ w, ¬ ∃ A, r ≤ cov σ w → Test σ L r w A := by
    by_contra! hf
    apply no_tests σ hn hkn lo hi he hr
    intro w
    obtain ⟨A,hA⟩ := hf w
    exact ⟨A,hA⟩
  have hw : r ≤ cov σ w := by
    by_contra hh
    exact h ⟨∅,fun hw => (hh hw).elim⟩
  refine ⟨w,hw,?_,?_⟩
  · intro A ha
    by_contra hf
    exact h ⟨A,fun _ => Or.inl (attack σ hL hr w hw ha hf)⟩
  · rintro x hx ⟨c,hc,ht⟩
    apply real_test σ hL hr hw hx hc
    by_contra! hh
    exact h ⟨{c},fun _ => Or.inr ⟨c,rfl,ht,hh⟩⟩

/-- Every profile admits a winner for whom a successful unrestricted
attack must meet all these conditions simultaneously. -/
theorem remaining [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) :
    ∃ w, r ≤ cov σ w ∧ ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∃ c, x c = 0) →
      ENNReal.ofReal (1 + 2 * L) < Biased.value σ x w →
      (∀ c, x c = 0 → r ≤ cov σ c ∧ lossAt σ {c} w < step L (cov σ c)) ∧
      Cross σ w x ∧
      ∃ a d, a ≠ d ∧ 0 < x a ∧ x a < x w ∧ 0 < x d ∧ x d < x w := by
  obtain ⟨w,hw,hb,hx⟩ := simultaneous σ hn hkn lo hi he hr
  refine ⟨w,hw,?_⟩
  intro x h0 hz hf
  have h : Cross σ w x := by
    by_contra hh
    exact hf.not_ge (no_cross σ (by linarith) hb h0 hz hh)
  refine ⟨?_,h,two_middle σ h0 h⟩
  intro c hc
  constructor
  · by_contra! hlow
    exact hf.not_ge (hx x h0 ⟨c,hc,hlow⟩)
  · by_contra! hhi
    exact hf.not_ge (real_test σ (by linarith) hr hw h0 hc hhi)

/-- In addition to binary tests, allow every nonnegative radius vector
with a zero, provided it has a low-coverage zero or avoids Cross. -/
def mixedW (k n : ℕ) [NeZero n] (r : ℝ) :=
  ⨆ σ : Profile k n, ⨅ w,
    (⨆ (S : Finset (Fin n)) (_ : S.Nonempty), Polar.value σ (· ∈ S) w) ⊔
    (⨆ (x : Fin n → ℝ) (_ : ∀ a, 0 ≤ x a) (_ : ∃ c, x c = 0)
      (_ : (∃ c, x c = 0 ∧ cov σ c < r) ∨ ¬ Cross σ w x),
      Biased.value σ x w)

theorem binary_le_mixed [NeZero n] : binaryW k n ≤ mixedW k n r := by
  apply iSup_mono
  intro σ
  apply iInf_mono
  intro w
  exact le_sup_left

theorem mixed_le_biased [NeZero n] : mixedW k n r ≤ Biased.W k n := by
  apply iSup_mono
  intro σ
  apply iInf_mono
  intro w
  apply sup_le
  · apply iSup_le
    intro A
    apply iSup_le
    rintro ⟨a,ha⟩
    let x := Biased.binary (· ∈ A)
    have hx : ∀ c, 0 ≤ x c := by intro c; unfold x Biased.binary; split <;> norm_num
    have hz : ∃ c, x c = 0 := ⟨a,ite_eq_left ha⟩
    apply le_iSup_of_le x
    apply le_iSup_of_le hx
    apply le_iSup_of_le hz
    simp only [x,Biased.value,Polar.value,Biased.inversion_binary,Biased.suffix_binary,le_refl]
  · apply iSup_le
    intro x
    apply iSup_le
    intro hx
    apply iSup_le
    intro hz
    apply iSup_le
    intro _
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hz le_rfl))

theorem exact_mixed [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) :
    mixedW k n r = ENNReal.ofReal (1 + 2 * L) := by
  apply le_antisymm
  · apply iSup_le
    intro σ
    obtain ⟨w,_,hb,hx⟩ := simultaneous σ hn hkn lo hi he hr
    apply iInf_le_of_le w
    refine sup_le (iSup_le fun A => iSup_le (hb A)) ?_
    apply iSup_le
    intro x
    apply iSup_le
    intro h
    apply iSup_le
    intro hz
    apply iSup_le
    rintro (hc|hc)
    · exact hx x h hc
    · exact no_cross σ (by linarith) hb h hz hc
  · exact (exact_polar hn hkn lo hi he).symm.le.trans
      ((polar_le_binary (by omega)).trans binary_le_mixed)

theorem binary_upper [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    binaryW k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  have hr : (1 + L) * (1 / (1 + L)) = 1 := by
    have hL : 1 + L ≠ 0 := by linarith
    field_simp
  exact binary_le_mixed.trans (exact_mixed hn hkn lo hi he hr).le

theorem exact_binary [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    binaryW k n = ENNReal.ofReal (1 + 2 * L) :=
  le_antisymm (binary_upper hn hkn lo hi he)
    ((exact_polar hn hkn lo hi he).symm.le.trans (polar_le_binary (by omega)))

end TopKVoting.TwoOmissions
