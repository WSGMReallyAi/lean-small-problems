module

public import LeanSmallProblems.TopKVoting.Omissions

/-!
# A sharp polar value at (10,7)

Two roots and two groups of four. On a root ballot the opposite group
gets a cyclic pair of slots. On the remaining ballots seven out of the
eight ordinary candidates are listed. Approximate the root share from below.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Ten
open Paper Polar Omissions
open scoped ENNReal

abbrev Name := Fin 10
abbrev Ballot := Fin 7 ↪ Name
def a : Name := 0
def b : Name := (0 : Fin 9).succ
def ord : Fin 8 ↪ Name := ⟨fun i => i.succ.succ, by intro i j h; simpa using h⟩
def X : Fin 4 ↪ Fin 8 :=
  ⟨Fin.castAdd 4, by intro i j h; apply Fin.ext; have e := congrArg Fin.val h; simp at e; omega⟩
def Y : Fin 4 ↪ Fin 8 :=
  ⟨Fin.natAdd 4, by intro i j h; apply Fin.ext; have e := congrArg Fin.val h; simp at e; omega⟩
lemma sep (i j) : X i ≠ Y j := by
  intro h
  have e := congrArg Fin.val h
  simp [X,Y] at e
  omega

lemma oa (i) : ord i ≠ a := Fin.succ_ne_zero i.succ
lemma ob (i) : ord i ≠ b := fun h => Fin.succ_ne_zero i (Fin.succ_injective 9 h)

def block (u v : Fin 4 ↪ Fin 8) (sep : ∀ i j, u i ≠ v j) (i : Fin 4) : Fin 6 ↪ Fin 8 :=
  ⟨Fin.append u ((cyclic (k := 2) (by norm_num : 2 ≤ 4) i).trans v),
    Fin.append_injective_iff.mpr ⟨u.injective, Function.Embedding.injective _,
      fun j _ => sep j _⟩⟩

def team (x : Name) (hx : ∀ i, ord i ≠ x) (u v : Fin 4 ↪ Fin 8)
    (hs : ∀ i j, u i ≠ v j) (i : Fin 4) : Ballot :=
  Fin.Embedding.cons ((block u v hs i).trans ord) (a := x)
    (by rintro ⟨j,h⟩; exact hx _ h)

def left := team a oa X Y sep
def right := team b ob Y X (fun i j => (sep j i).symm)
def rest (i : Fin 8) : Ballot := (cyclic (k := 7) (by norm_num : 7 ≤ 8) i).trans ord

abbrev Voters (p q : ℕ) := ((Fin p × Fin 4) ⊕ (Fin p × Fin 4) ⊕ (Fin q × Fin 8))

def report (p q : ℕ) : Voters p q → Ballot
  | .inl i => left i.2
  | .inr (.inl i) => right i.2
  | .inr (.inr i) => rest i.2

def loss (L : ℝ) (S : Name → Prop) (w : Name) (t : Ballot) :=
  gain t S w - L * base t S

lemma total (p q : ℕ) (g : Ballot → ℝ) :
    ∑ i, g (report p q i) = p * ((∑ i, g (left i)) + ∑ i, g (right i)) +
      q * ∑ i, g (rest i) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, report, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma weak {L : ℝ} (hL : 0 ≤ L) (S : Name → Prop) (w : Name) (t : Ballot) :
    -L ≤ loss L S w t := by
  have hb : base t S ≤ 1 := by unfold base; split <;> norm_num
  unfold loss
  linarith [mul_le_mul_of_nonneg_left hb hL, gain_nonneg t S w]

lemma missed {L : ℝ} (hL : 0 ≤ L) {S : Name → Prop} {w : Name} (hw : ¬ S w)
    {t : Ballot} (hm : ∀ j, t j ≠ w) : 1 - L ≤ loss L S w t := by
  have hg : gain t S w = 1 := by
    refine ite_eq_right ?_
    rintro ⟨c,hc,rfl | ⟨j,hj,_⟩⟩
    · exact hw hc
    · exact hm j hj
  have hb : base t S ≤ 1 := by unfold base; split <;> norm_num
  rw [loss,hg]
  linarith [mul_le_mul_of_nonneg_left hb hL]

lemma inactive (L : ℝ) {w : Name} {t : Ballot} (hm : ∀ j, t j ≠ w) :
    loss L (· ≠ w) w t = 1 := by
  have he : ∀ c, ¬ Above t w c := fun _ ⟨j,hj,_⟩ => hm j hj
  simp [loss, base, gain, he]

lemma team_miss {x y : Name} (hne : x ≠ y) (hy : ∀ i, ord i ≠ y)
    {hx u v hs} (i) (j) : team x hx u v hs i j ≠ y := by
  cases j using Fin.cases with
  | zero => exact hne
  | succ j => exact hy _

lemma home (L : ℝ) {x w : Name} (hne : w ≠ x) {t : Ballot} (he : t 0 = x) :
    loss L (· = x) w t = 1 := by
  have ha (c) (hc : c ≠ x) : ¬ Above t c x := by
    rintro ⟨i,hi,⟨j,hj,h⟩|h⟩
    · rw [t.injective (hj.trans he.symm)] at h; omega
    · exact h ⟨0,he⟩
  have hb : base t (· = x) = 0 := by
    apply ite_eq_right
    rintro ⟨c,d,h,hc,hd⟩
    exact ha c hc (hd ▸ h)
  have hg : gain t (· = x) w = 1 := by
    apply ite_eq_right
    rintro ⟨c,hc,hw⟩
    exact (hc ▸ hw : w = x ∨ Above t w x).elim hne (ha _ hne)
  rw [loss,hb,hg]; ring

lemma foreign {x y : Name} (hx : ∀ j, ord j ≠ x) (hy : ∀ j, ord j ≠ y)
    (u v : Fin 4 ↪ Fin 8) (hs : ∀ i j, u i ≠ v j)
    (L : ℝ) (hL : 0 ≤ L) (j : Fin 4) :
    2 - 4 * L ≤ ∑ i, loss L (· = y) (ord (v j)) (team x hx u v hs i) := by
  let P := ballot (by norm_num : 2 ≤ 4)
  have h (i : Fin 4) : 1 - hit P j i - L ≤
      loss L (· = y) (ord (v j)) (team x hx u v hs i) := by
    by_cases he : j ∈ P i
    · simpa [hit,he] using weak hL (· = y) (ord (v j)) (team x hx u v hs i)
    rw [hit, ite_eq_right he, sub_zero]
    apply missed (S := (· = y)) (w := ord (v j)) hL (hy _)
    intro t
    cases t using Fin.cases with
    | zero => exact (hx _).symm
    | succ t =>
      apply ord.injective.ne
      change block u v hs i t ≠ v j
      change Fin (4 + 2) at t
      cases t using Fin.addCases with
      | left t => simpa [block] using hs t j
      | right t =>
        have hn : cyclic (by norm_num : 2 ≤ 4) i t ≠ j :=
          fun e => he (mem_map.mpr ⟨t,mem_univ _,e⟩)
        simpa [block] using v.injective.ne hn
  have hu := sum_le_sum (s := univ) fun i _ => h i
  have hh : ∑ i, hit P j i = (2:ℝ) := by
    simpa [votes,P] using balanced (by norm_num : 2 ≤ 4) j
  simp [sum_sub_distrib, hh] at hu
  linarith

lemma neutral {x : Name} (hx : ∀ i, ord i ≠ x) (L : ℝ) (hL : 0 ≤ L) (j : Fin 8) :
    1 - 8 * L ≤ ∑ i, loss L (· = x) (ord j) (rest i) := by
  let P := ballot (by norm_num : 7 ≤ 8)
  have h (i : Fin 8) : 1 - hit P j i - L ≤ loss L (· = x) (ord j) (rest i) := by
    by_cases he : j ∈ P i
    · simpa [hit,he] using weak hL (· = x) (ord j) (rest i)
    rw [hit, ite_eq_right he, sub_zero]
    apply missed (S := (· = x)) (w := ord j) hL (hx _)
    intro t
    apply ord.injective.ne
    exact fun e => he (mem_map.mpr ⟨t,mem_univ _,e⟩)
  have hu := sum_le_sum (s := univ) fun i _ => h i
  have hh : ∑ i, hit P j i = (7:ℝ) := by
    simpa [votes,P] using balanced (by norm_num : 7 ≤ 8) j
  simp [sum_sub_distrib, hh] at hu
  linarith

lemma split_names (w : Name) :
    w = a ∨ w = b ∨ (∃ i, w = ord (X i)) ∨ ∃ i, w = ord (Y i) := by
  cases w using Fin.cases with
  | zero => exact .inl rfl
  | succ w =>
    cases w using Fin.cases with
    | zero => exact .inr (.inl rfl)
    | succ w =>
      change Fin (4 + 4) at w
      cases w using Fin.addCases with
      | left j => exact .inr (.inr (.inl ⟨j,rfl⟩))
      | right j => exact .inr (.inr (.inr ⟨j,rfl⟩))

lemma attack (p q : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hr : 0 < p * (4 - 4 * L) + q * 8)
    (ho : 0 < p * (6 - 4 * L) + q * (1 - 8 * L)) (w : Name) :
    ∃ S : Name → Prop, ((∃ c, S = (· = c)) ∨ S = (· ≠ w)) ∧
      0 < ∑ i, loss L S w (report p q i) := by
  have hv (x : Name) (r : Fin 4 → Ballot) :
      -(4 * L) ≤ ∑ i, loss L (· ≠ x) x (r i) := by
    simpa using sum_le_sum (s := univ) (fun i _ => weak hL (· ≠ x) x (r i))
  have hr' (x : Name) (hx : ∀ i, ord i ≠ x) :
      (∑ i, loss L (· ≠ x) x (rest i)) = 8 := by
    simp [show ∀ i, loss L (· ≠ x) x (rest i) = 1 from
      fun i => inactive L fun _ => hx _]
  have hab : a ≠ b := (Fin.succ_ne_zero (0 : Fin 9)).symm
  rcases split_names w with rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · refine ⟨_, Or.inr rfl, ?_⟩
    rw [total p q (loss L _ _), hr' a oa]
    have h : ∀ i, loss L (· ≠ a) a (right i) = 1 :=
      fun i => inactive L (team_miss hab.symm oa i)
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith only [hr, mul_le_mul_of_nonneg_left (hv a left) (Nat.cast_nonneg (α := ℝ) p)]
  · refine ⟨_, Or.inr rfl, ?_⟩
    rw [total p q (loss L _ _), hr' b ob]
    have h : ∀ i, loss L (· ≠ b) b (left i) = 1 :=
      fun i => inactive L (team_miss hab ob i)
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith only [hr, mul_le_mul_of_nonneg_left (hv b right) (Nat.cast_nonneg (α := ℝ) p)]
  · refine ⟨_, Or.inl ⟨a,rfl⟩, ?_⟩
    rw [total p q (loss L _ _)]
    have h : ∀ i, loss L (· = a) (ord (X j)) (left i) = 1 :=
      fun _ => home L (oa _) rfl
    have hb : 2 - 4 * L ≤ ∑ i, loss L (· = a) (ord (X j)) (right i) :=
      foreign ob oa Y X (fun i j => (sep j i).symm) L hL j
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith only [ho, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_left (neutral oa L hL (X j)) (Nat.cast_nonneg (α := ℝ) q)]
  · refine ⟨_, Or.inl ⟨b,rfl⟩, ?_⟩
    rw [total p q (loss L _ _)]
    have h : ∀ i, loss L (· = b) (ord (Y j)) (right i) = 1 :=
      fun _ => home L (ob _) rfl
    have hb : 2 - 4 * L ≤ ∑ i, loss L (· = b) (ord (Y j)) (left i) :=
      foreign oa ob X Y sep L hL j
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith only [ho, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_left (neutral ob L hL (Y j)) (Nat.cast_nonneg (α := ℝ) q)]

/-- For every target below the proposed optimum, choose integer multiplicities.
Rounding the root share down can only help the root attacks. -/
lemma multiplicities {L : ℝ} (hL : 0 ≤ L) (hl : L < slope) :
    ∃ p q : ℕ, 0 < q ∧ 0 < p * (4 - 4 * L) + q * 8 ∧
      0 < p * (6 - 4 * L) + q * (1 - 8 * L) := by
  have h1 : 0.44 < cut := by unfold cut; linarith [slope_bounds.1]
  have h2 : cut < 0.46 := by unfold cut; linarith [slope_bounds.2]
  have hgap : 0 < slope - L := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (10 / (slope - L))
  rw [div_lt_iff₀ hgap] at hN
  have hn : (0:ℝ) < N := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh hgap.le]
  let p := ⌊2 * cut * N⌋₊
  have hp : (p : ℝ) ≤ 2 * cut * N := Nat.floor_le
    (mul_nonneg (by linarith) hn.le)
  have hp' : 2 * cut * N < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn' : p < N := by
    have : (p : ℝ) < N := by linarith [mul_lt_mul_of_pos_right h2 hn]
    exact_mod_cast this
  refine ⟨p,N-p,by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hn'.le]
  · linarith only [hN, mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 1 + L),
      congrArg (fun x : ℝ => x * N) cut_eq,
      mul_nonneg (by linarith : 0 ≤ cut - 0.44) (show 0 ≤ (N:ℝ) * (slope - L) by linarith)]
  · have he : 1 - 8 * slope + (5 + 4 * slope) * (2 * cut) = 0 := by
      linarith only [cut_eq, show cut = 4 * slope - 4.5 from rfl]
    linarith only [mul_lt_mul_of_pos_right hp' (by linarith : 0 < 5 + 4 * L),
      congrArg (fun x : ℝ => x * N) he, hN, hl, slope_bounds.2,
      mul_nonneg (by linarith : 0 ≤ 0.46 - cut) (show 0 ≤ (N:ℝ) * (slope - L) by linarith)]

theorem lower : ENNReal.ofReal ((9 + Real.sqrt 353) / 8) ≤ Polar.W 7 10 := by
  by_contra! hh
  obtain ⟨D,_,hD,hu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  have hD' := (ENNReal.ofReal_lt_ofReal_iff
    (by positivity : 0 < (9 + Real.sqrt 353) / 8)).mp hu
  let L := max 0 ((D - 1) / 2)
  have hL : 0 ≤ L := le_max_left _ _
  have hlt : L < slope := by
    apply max_lt
    · linarith [slope_bounds.1]
    · unfold Omissions.slope; linarith
  obtain ⟨p,q,hq,hr,ho⟩ := multiplicities hL hlt
  have : Nonempty (Voters p q) := ⟨.inr (.inr (⟨0,hq⟩,0))⟩
  let σ : Profile 7 10 := { voters := Voters p q, report := report p q }
  apply hD.not_ge
  refine le_trans (b := ⨅ w, restricted σ w) (le_iInf fun w => ?_)
    (le_iSup (fun τ : Profile 7 10 => ⨅ w, restricted τ w) σ)
  obtain ⟨S,hs,ha⟩ := attack p q hL hr ho w
  have hh' : value σ S w ≤ restricted σ w := by
    rcases hs with ⟨c,rfl⟩|rfl
    · exact le_sup_of_le_left (le_iSup (fun c => value σ (· = c) w) c)
    · exact le_sup_of_le_right (le_iSup (fun c => value σ (· ≠ c) w) w)
  refine le_trans (b := ENNReal.ofReal (1 + 2 * L)) (ENNReal.ofReal_le_ofReal ?_) ?_
  · linarith [show (D - 1) / 2 ≤ L from le_max_right _ _]
  apply le_trans _ hh'
  apply le_of_not_ge
  intro h
  have he := (ratio_le (sum_nonneg fun i _ => add_nonneg (base_nonneg (σ.report i) S)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (gain_nonneg _ _ w)))
    (sum_nonneg fun i _ => base_nonneg (σ.report i) S) (by linarith : 1 ≤ 1 + 2 * L)).mp h
  change 0 < ∑ i, loss L S w (σ.report i) at ha
  unfold loss at ha
  rw [sum_sub_distrib, ← mul_sum] at ha
  rw [sum_add_distrib, ← mul_sum] at he
  linarith

theorem exact_polar : Biased.polarW 7 10 = ENNReal.ofReal ((9 + Real.sqrt 353) / 8) := by
  rw [Biased.polar_eq]
  exact le_antisymm (Omissions.upper (s := 3) (Or.inr (Or.inl ⟨rfl,le_rfl⟩)) rfl) lower

end TopKVoting.Ten
