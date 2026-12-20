module

public import LeanSmallProblems.TopKVoting.Subset

/-! # The polar value just below the seven-candidate threshold -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SmallPolar
open Paper PolarLimit Biased Ballots Simultaneous Price
variable {n k : ℕ} [NeZero n] {L r : ℝ}

omit [NeZero n] in
lemma joint (t : Fin n → ℝ) (z : Fin n → Fin n → ℝ)
    (ht : ∑ i, t i = (n : ℝ) - 2)
    (hz : ∀ w c, 0 ≤ z w c) (sym : ∀ w c, z w c = z c w)
    (cap : ∀ c, ∑ w ∈ univ.erase c, z w c = 1 - t c)
    {a b : Fin n} (hab : a ≠ b) : 1 - t a - t b ≤ z a b := by
  let v := fun i => (if i = a then 0 else z a i) + (if i = b then 0 else z b i)
  have aux (c) : ∑ i, (if i = c then 0 else z c i) = 1 - t c := by
    rw [← add_sum_erase _ _ (mem_univ c),ite_eq_left rfl,zero_add,← cap]
    exact sum_congr rfl fun i hi => (ite_eq_right (mem_erase.mp hi).1).trans (sym _ _)
  have hv (i) : v i ≤ 1 - t i - (if i = a then 1 - t a - z a b else 0)
      - (if i = b then 1 - t b - z a b else 0) := by
    by_cases ha : i = a
    · subst i; simp [v,hab,sym b a]
    by_cases hb : i = b
    · subst i; simp [v,hab.symm]
    have sub : ({a,b} : Finset _) ⊆ univ.erase i := by
      intro u hu
      rcases (by simpa using hu : u = a ∨ u = b) with rfl|rfl
      · exact mem_erase.mpr ⟨Ne.symm ha,mem_univ _⟩
      · exact mem_erase.mpr ⟨Ne.symm hb,mem_univ _⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := fun u => z u i) sub (fun u _ _ => hz u i)
    rw [sum_pair hab,cap] at h
    simpa [v,ha,hb] using h
  have hh := sum_le_sum (s := univ) fun i _ => hv i
  simp only [v,sum_add_distrib,aux,sum_sub_distrib,ht] at hh
  simp at hh
  linarith

theorem obstruction (hn : 5 ≤ n) (lo : 1.224 ≤ L) (hi : L ≤ 1.225)
    (hr : (1 + L) * r = 1) (eq : r = 2 * (L - 1))
    (p t : Fin n → ℝ) (z : Fin n → Fin n → ℝ)
    (_h0 : ∀ w, 0 ≤ p w) (hp : ∀ w, p w ≤ t w) (ht : ∑ w, t w = (n : ℝ) - 2)
    (hz : ∀ w c, 0 ≤ z w c) (sym : ∀ w c, z w c = z c w)
    (cap : ∀ c, ∑ w ∈ univ.erase c, z w c = 1 - t c)
    (bad : ∀ w, r ≤ t w → ∃ c, p w < p c ∧ p w < step L (p c) ∧
      t w < t c + step L (p c) ∧ 1 - t c - step L (p c) < z w c) : False := by
  have hL : 1 ≤ L := by linarith
  have hu : r + step L r = 2 - L := by unfold step; linarith
  have hv : step L (step L r) ≤ L - 1 := by
    have h1 := step_lt hL (show step L r ≤ 0.328 by linarith)
    unfold step at *
    linarith
  let M := univ.filter fun c => r ≤ t c ∧
    ∃ w, p w < p c ∧ 1 - t c - step L (p c) < z w c
  have stop (w c) (hw : p w < p c) (hc : 1 - t c - step L (p c) < z w c) :
      t c < r := by
    by_contra! h
    obtain ⟨j,hj,hmax⟩ := exists_max_image M p
      ⟨c,mem_filter.mpr ⟨mem_univ _,h,w,hw,hc⟩⟩
    obtain ⟨hjt,i,hij,hzj⟩ := (mem_filter.mp hj).2
    obtain ⟨d,hjd,hpd,_,hd⟩ := bad j hjt
    have htd : t d < r := by
      by_contra! h'
      exact hjd.not_ge (hmax d (mem_filter.mpr ⟨mem_univ _,h',j,hjd,hd⟩))
    have hfd := step_lt hL ((hp d).trans htd.le)
    have hfj := step_lt hL (hpd.le.trans hfd)
    have sub : ({i,d} : Finset _) ⊆ univ.erase j := by
      intro x hx
      rcases (by simpa using hx : x = i ∨ x = d) with rfl|rfl
      · exact mem_erase.mpr ⟨fun e => hij.ne (congrArg p e),mem_univ _⟩
      · exact mem_erase.mpr ⟨fun e => hjd.ne (congrArg p e.symm),mem_univ _⟩
    have hs := sum_le_sum_of_subset_of_nonneg (f := fun x => z x j) sub (fun x _ _ => hz x j)
    rw [sum_pair (show i ≠ d from fun e => (hij.trans hjd).ne (congrArg p e)), cap, sym d j] at hs
    linarith
  obtain ⟨d,_,hd⟩ := exists_max_image univ p univ_nonempty
  have htd : t d < r := by
    by_contra! h
    obtain ⟨c,hc,_⟩ := bad d h
    exact hc.not_ge (hd c (mem_univ _))
  let H := univ.filter fun w => r ≤ t w
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have bound (i) : t i ≤ 0.45 + (if i ∈ H then 0.33 else 0) := by
    split
    next hi' =>
      obtain ⟨c,hc,_,ht,hz⟩ := bad i (mem_filter.mp hi').2
      have htc := stop i c hc hz
      linarith [step_lt hL ((hp c).trans htc.le)]
    next hi' =>
      have hti : t i < r := lt_of_not_ge fun h => hi' (mem_filter.mpr ⟨mem_univ _,h⟩)
      linarith
  have high : 2 < H.card := by
    by_contra! h
    have hc : (H.card : ℝ) ≤ 2 := by exact_mod_cast h
    have hs := sum_le_sum (s := univ) fun i _ => bound i
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin,ht] at hs
    linarith
  have two : ∃ b, b ≠ d ∧ t b < r := by
    by_contra! h
    have point (i) (hi : i ∈ H) : 1 - t d - step L r ≤ z i d := by
      obtain ⟨c,hc,_,_,hz⟩ := bad i (mem_filter.mp hi).2
      have he : c = d := by
        by_contra he
        exact (stop i c hc hz).not_ge (h c he)
      subst c
      linarith [step_lt hL ((hp d).trans htd.le)]
    have sub : H ⊆ univ.erase d := by
      intro i hi
      exact mem_erase.mpr ⟨fun e => htd.not_ge (e ▸ (mem_filter.mp hi).2),mem_univ _⟩
    have hs := (sum_le_sum point).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hz i d))
    rw [cap,sum_const,nsmul_eq_mul] at hs
    have hh : (3:ℝ) ≤ H.card := by exact_mod_cast high
    nlinarith [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 1 - t d - step L r by linarith)]
  obtain ⟨b,hbd,hb⟩ := two
  choose f hpf _hpf htf hzf using bad
  let g : H → Fin n := fun i => f i.val (mem_filter.mp i.property).2
  have prop (i : H) : t (g i) < r ∧ 1 - t (g i) - step L r < z i.val (g i) := by
    have hv := hzf i.val (mem_filter.mp i.property).2
    have ht : t (g i) < r := stop _ _ (hpf _ _) hv
    exact ⟨ht,lt_of_le_of_lt (sub_le_sub_left (step_lt hL ((hp _).trans ht.le)) _) hv⟩
  have inj : Function.Injective g := by
    intro i j he
    by_contra hnij
    let c := g i
    have hi' : t c < r := (prop i).1
    have hj' := (prop j).2
    rw [← he] at hj'
    obtain ⟨a,ha,hac⟩ : ∃ a, t a < r ∧ a ≠ c := by
      by_cases h : c = d
      · exact ⟨b,hb,h.symm ▸ hbd⟩
      · exact ⟨d,htd,Ne.symm h⟩
    have ne (x : H) {v} (h : t v < r) : x.val ≠ v :=
      fun e => h.not_ge (e ▸ (mem_filter.mp x.property).2)
    have hij : i.val ≠ j.val := fun h => hnij (Subtype.ext h)
    have sub : ({i.val,j.val,a} : Finset _) ⊆ univ.erase c := by
      intro u hu
      rcases (by simpa using hu : u = i.val ∨ u = j.val ∨ u = a) with rfl|rfl|rfl
      · exact mem_erase.mpr ⟨ne i hi',mem_univ _⟩
      · exact mem_erase.mpr ⟨ne j hi',mem_univ _⟩
      · exact mem_erase.mpr ⟨hac,mem_univ _⟩
    have hs := sum_le_sum_of_subset_of_nonneg (f := fun u => z u c) sub (fun u _ _ => hz u c)
    rw [sum_insert (by simp [hij,ne i ha]),sum_pair (ne j ha),cap] at hs
    have hq := joint t z ht hz sym cap hac
    have hi'' := (prop i).2
    change 1 - t c - step L r < z j.val c at hj'
    change 1 - t c - step L r < z i.val c at hi''
    linarith
  have sub : univ.image g ⊆ Hᶜ := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_compl.mpr fun h => (prop i).1.not_ge (mem_filter.mp h).2
  have hs := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_compl,Fintype.card_fin] at hs
  have ht' := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin,ht] at ht'
  have h6 : (6:ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
  have hc : 2 * (H.card : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * H.card ≤ n)
  linarith

theorem upper (hn : 5 ≤ n) (hk : k + 2 = n) (lo : 1.224 ≤ L) (hi : L ≤ 1.225)
    (sq : 2 * L ^ 2 = 3) : polarW k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  have hr : (1 + L) * (2 * (L - 1)) = 1 := by linarith
  apply from_failure (by omega) (by omega) (by linarith) hr
  intro p t z h0 hp ht hz hs hc hbad
  have hm : (k : ℝ) + 2 = n := by exact_mod_cast hk
  apply obstruction hn lo hi hr rfl p t z h0 hp (by linarith) hz hs _ hbad
  intro c
  rw [hc,show (n : ℝ) - k - 1 = 1 by linarith,one_mul]

/-- Omit a and the image of d after skipping a. -/
def ballot (a : Fin 6) (d : Fin 5) : Report 4 6 :=
  ⟨a.succAbove ∘ d.succAbove,
    Fin.succAbove_right_injective.comp Fin.succAbove_right_injective⟩

lemma absent_root (a : Fin 6) (d : Fin 5) (x) : ¬ Above (ballot a d) a x := by
  rintro ⟨i,hi,_⟩
  exact Fin.succAbove_ne a _ hi

lemma absent_child (a : Fin 6) (d : Fin 5) (x) :
    safe (ballot a d) (a.succAbove d) x := by
  rintro ⟨i,hi,_⟩
  exact Fin.succAbove_ne d i (Fin.succAbove_right_injective hi)

lemma missing {w : Fin 6} (b : Report 4 6) (T : ℝ)
    (h : ∀ j, ¬ Above b w j) : loss T (· ≠ w) w b = 1 := by
  simp [loss,Polar.base,Polar.gain,h]

/-- Roots 0,1 have a single positive radius. Each child has a single zero. -/
def core (i j : Fin 6) : Prop :=
  if i.val < 2 then j ≠ i else j = (if i.val < 4 then 0 else 1)

def testRow (i : Fin 6) := binary (core i)

lemma nn (i j) : 0 ≤ testRow i j := by
  unfold testRow binary
  split <;> norm_num

variable {T : ℝ}

/-- Four equal masses and mass 2(L-1) on the ballot missing both roots. -/
lemma margin (lo : 1.224 ≤ L) (sq : 2 * L ^ 2 = 3) (ht : 0 ≤ T) (hlt : T < L)
    (i : Fin 6) :
    0 < loss T (core i) i (ballot 0 1) + loss T (core i) i (ballot 0 2) +
      loss T (core i) i (ballot 1 3) + loss T (core i) i (ballot 1 4) +
      2 * (L - 1) * loss T (core i) i (ballot 0 0) := by
  have h0 : 0 ≤ 2 * (L - 1) := by linarith
  have last := mul_le_mul_of_nonneg_left (weak ht (core i) i (ballot 0 0)) h0
  have h1 : 0 < 1 - T - T + 1 + 1 + 2 * (L - 1) * (-T) := by
    nlinarith [mul_pos (show 0 < L by linarith) (sub_pos.mpr hlt)]
  by_cases hr : i.val < 2
  · have eq : core i = (· ≠ i) := by funext j; simp [core,hr]
    rw [eq]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [missing _ _ (absent_root 0 1),missing _ _ (absent_root 0 2),
        missing _ _ (absent_root 0 0)]
      linarith only [hlt,weak ht (· ≠ 0) 0 (ballot 1 3),weak ht (· ≠ 0) 0 (ballot 1 4)]
    · have hm (j) : ¬ Above (ballot 0 0) 1 j := absent_child 0 0 j
      rw [missing _ _ (absent_root 1 3),missing _ _ (absent_root 1 4),missing _ _ hm]
      linarith only [hlt,weak ht (· ≠ 1) 1 (ballot 0 1),weak ht (· ≠ 1) 1 (ballot 0 2)]
  by_cases hc : i.val < 4
  · have eq : core i = (· = 0) := by funext j; simp [core,hr,hc]
    have ne : i ≠ 0 := by omega
    rw [eq] at last ⊢
    rw [home T ne (by decide) (show ballot 1 3 0 = 0 from rfl),
      home T ne (by decide) (show ballot 1 4 0 = 0 from rfl)]
    rcases (show i = 2 ∨ i = 3 by omega) with h|h
    · have hh : safe (ballot 0 1) i 0 :=
        h.symm ▸ (show safe (ballot 0 1) 2 0 from absent_child 0 1 0)
      linarith only [last,h1,full ht ne hh,weak ht (· = 0) i (ballot 0 2)]
    · have hh : safe (ballot 0 2) i 0 :=
        h.symm ▸ (show safe (ballot 0 2) 3 0 from absent_child 0 2 0)
      linarith only [last,h1,full ht ne hh,weak ht (· = 0) i (ballot 0 1)]
  · have eq : core i = (· = 1) := by funext j; simp [core,hr,hc]
    have ne : i ≠ 1 := by omega
    rw [eq] at last ⊢
    rw [home T ne (by decide) (show ballot 0 1 0 = 1 from rfl),
      home T ne (by decide) (show ballot 0 2 0 = 1 from rfl)]
    rcases (show i = 4 ∨ i = 5 by omega) with h|h
    · have hh : safe (ballot 1 3) i 1 :=
        h.symm ▸ (show safe (ballot 1 3) 4 1 from absent_child 1 3 1)
      linarith only [last,h1,full ht ne hh,weak ht (· = 1) i (ballot 1 4)]
    · have hh : safe (ballot 1 4) i 1 :=
        h.symm ▸ (show safe (ballot 1 4) 5 1 from absent_child 1 4 1)
      linarith only [last,h1,full ht ne hh,weak ht (· = 1) i (ballot 1 3)]

lemma election (lo : 1.224 ≤ L) (sq : 2 * L ^ 2 = 3) (ht : 0 ≤ T) (hlt : T < L) :
    ∃ σ : Profile 4 6, All σ id testRow (fun _ => T) := by
  apply (Simultaneous.possible (fun _ => ht) nn).mpr
  rintro ⟨p,hp⟩
  have cost (b : Report 4 6) : ∑ i, p i * loss T (core i) i b ≤ 0 := by
    simpa only [scores,id_eq,testRow,inversion_binary,suffix_binary,loss] using hp.2.2 b
  have pos : ∃ i, 0 < p i := by
    by_contra! h
    linarith only [hp.2.1,sum_nonpos (s := univ) fun i _ => h i]
  obtain ⟨i,hi⟩ := pos
  have big := sum_pos' (s := univ)
    (fun j _ => mul_nonneg (hp.1 j) (margin lo sq ht hlt j).le)
    ⟨i,mem_univ _,mul_pos hi (margin lo sq ht hlt i)⟩
  simp_rw [mul_add,mul_left_comm (p _) (2 * (L - 1)),sum_add_distrib,← mul_sum] at big
  linarith only [big,cost (ballot 0 1),cost (ballot 0 2),cost (ballot 1 3),cost (ballot 1 4),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (L - 1) by linarith) (cost (ballot 0 0))]

/-- The same six-name instance works on the first five names by projection. -/
theorem lower (hn : 5 ≤ n) (hn' : n ≤ 6) (hk : k + 2 = n)
    (lo : 1.224 ≤ L) (sq : 2 * L ^ 2 = 3) : ENNReal.ofReal (1 + 2 * L) ≤ polarW k n := by
  apply approach (by linarith)
  intro T ht hlt
  obtain ⟨σ,hσ⟩ := election lo sq ht hlt
  let s := Fin.castLEEmb hn'
  obtain ⟨τ,hτ⟩ := descend s (h := k) (by omega) σ
  unfold polarW
  apply le_iSup_of_le τ
  apply le_iInf
  intro i
  have h := (hτ i _ T ht (nn (s i)) (hσ (s i))).le
  by_cases hr : i.val < 2
  · have he : testRow (s i) ∘ s = binary (· ≠ i) := by
      funext j
      simp [testRow,Function.comp_apply,binary,core,s,hr,Fin.ext_iff]
    rw [he] at h
    exact h.trans ((le_iSup (fun c => value τ (binary (· ≠ c)) i) i).trans le_sup_right)
  · let d : Fin n := if i.val < 4 then ⟨0,by omega⟩ else ⟨1,by omega⟩
    have he : testRow (s i) ∘ s = binary (· = d) := by
      funext j
      classical
      have e : core (s i) (s j) ↔ j = d := by
        unfold core
        rw [ite_eq_right (show ¬ (s i).val < 2 from hr)]
        have ed : (if (s i).val < 4 then (0 : Fin 6) else 1) = s d := by
          unfold d
          change (if i.val < 4 then (0 : Fin 6) else 1) = _
          split <;> rfl
        rw [ed,s.injective.eq_iff]
      change (if core (s i) (s j) then (0 : ℝ) else 1) = _
      simp only [binary,e]
      split_ifs <;> rfl
    rw [he] at h
    exact h.trans ((le_iSup (fun c => value τ (binary (· = c)) i) d).trans le_sup_left)

theorem exact_value (hn : 5 ≤ n) (hn' : n ≤ 6) (hk : k + 2 = n) :
    polarW k n = ENNReal.ofReal (1 + Real.sqrt 6) := by
  let L := Real.sqrt 6 / 2
  have sq : 2 * L ^ 2 = 3 := by
    unfold L
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  have nn' : 0 ≤ L := by unfold L; positivity
  have lo : 1.224 ≤ L := by nlinarith
  have hi : L ≤ 1.225 := by nlinarith
  rw [show Real.sqrt 6 = 2 * L by unfold L; ring]
  exact le_antisymm (upper hn hk lo hi sq) (lower hn hn' hk lo sq)

end TopKVoting.SmallPolar
