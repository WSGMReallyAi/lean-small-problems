module

public import LeanSmallProblems.TopKVoting.Quota

/-! # Protect all candidates with a single six-copy rule at 11/3 -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Quota
open Paper Polar Linear TwoOmissions Cycles Load Paths Square PolarLimit Cut RingCut

variable {k n : ℕ} {σ : Profile k n} {S : Finset (Fin n)}
  {g : Fin n → Fin n} {a w : Fin n}

def Donor (σ : Profile k n) (g : Fin n → Fin n) (a : Fin n) :=
  3 * h σ a (g a) < 1 - cov σ a

open Classical in
def split (P : Fin n → Prop) (a b : Fin n) (j : Fin 6) : Slot n :=
  (if j.val < 2 then a else if j.val < 4 then b else
   if j.val = 4 then (if P b then b else a) else (if P a then a else b), false)

def fee (σ : Profile k n) (f : Copies σ 6 → Slot n) (w : Fin n) (i : σ.voters) :=
  fraction (σ := σ) f (w,false) i + fraction (σ := σ) f (w,true) i

lemma six (P : Fin n → Prop) (a b : Fin n) (hne : a ≠ b) (w : Fin n) :
    let r := (((univ.filter fun j => split P a b j = (w,false)).card : ℝ) / 6 +
      ((univ.filter fun j => split P a b j = (w,true)).card : ℝ) / 6)
    (w ≠ a → w ≠ b → r = 0) ∧ r ≤ 2/3 ∧
    (¬ P w → r ≤ 1/2 ∧ ((P a ∨ P b) → r ≤ 1/3)) := by
  classical
  intro r
  have diff (hw : w ≠ a) (hw' : w ≠ b) : r = 0 := by
    have hv (j : Fin 6) : (split P a b j).1 ≠ w := by
      unfold split; split_ifs <;> simp [Ne.symm hw,Ne.symm hw']
    have hz (e : Bool) (j : Fin 6) : split P a b j ≠ (w,e) :=
      fun he => hv j (congrArg Prod.fst he)
    simp [r,hz]
  have sum6 (z : Fin 6 → ℕ) : ∑ j, z j = z 0 + z 1 + z 2 + z 3 + z 4 + z 5 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
    rfl
  refine ⟨diff,?_⟩
  by_cases h : w = a ∨ w = b
  · rcases h with h|h <;> subst w <;> by_cases ha : P a <;> by_cases hb : P b <;>
      norm_num [r,card_filter,sum6,split,ha,hb,hne,Ne.symm hne]
  rw [diff (not_or.mp h).1 (not_or.mp h).2]
  norm_num

/-- One allocation for the whole profile. Only the expected fee depends on the winner. -/
theorem plan (hk : k + 2 = n) (P : Fin n → Prop) (σ : Profile k n) :
    ∃ (f : Copies σ 6 → Slot n), ∃ A q, Fits (menu σ A) q f ∧
      ∀ w i, let r := fee σ f w i
             let m := 1 - hit (listed σ.report) w i
             0 ≤ r ∧ r ≤ 2/3 * m ∧ (¬ P w → r ≤ 0.5 * m ∧
               ∀ a, P a → r ≤ 0.5 * m - 1/6 * ((1 - hit (listed σ.report) a i) * m)) := by
  classical
  choose l b ne pair using fun i => card_eq_two.mp (missing_card σ hk i)
  let f : Copies σ 6 → Slot n := fun j => split P (l j.1) (b j.1) j.2
  refine ⟨f,fun _ => univ,fun c => (univ.filter fun j => f j = c).card,
    ⟨?_,fun _ => le_rfl⟩,?_⟩
  · intro j
    refine mem_filter.mpr ⟨mem_univ _,?_,Or.inr (mem_univ _)⟩
    rw [pair]
    unfold f split
    split_ifs <;> simp
  intro w i r m
  have pay : 0 ≤ r := by unfold r fee fraction; positivity
  have fact : (w ≠ l i → w ≠ b i → r = 0) ∧ r ≤ 2/3 ∧
      (¬ P w → r ≤ 1/2 ∧ ((P (l i) ∨ P (b i)) → r ≤ 1/3)) := by
    simpa only [r,fee,fraction,f,Nat.cast_ofNat] using six P _ _ (ne i) w
  have off (a) : a ∉ listed σ.report i ↔ a = l i ∨ a = b i := by
    rw [← mem_compl,← show missing σ i = (listed σ.report i)ᶜ from rfl,
      pair,mem_insert,mem_singleton]
  refine ⟨pay,?_⟩
  by_cases hw : w ∈ listed σ.report i
  · have h0 := not_or.mp (mt (off w).mpr (not_not.mpr hw))
    simp [m,hit,hw,fact.1 h0.1 h0.2]
  simp only [m,hit,hw,ite_false,sub_zero,mul_one]
  refine ⟨fact.2.1,fun hn => ⟨by linarith [(fact.2.2 hn).1],?_⟩⟩
  intro a ha
  split
  · linarith [(fact.2.2 hn).1]
  next he =>
    have h : P (l i) ∨ P (b i) := by
      rcases (off a).mp he with e|e <;> rw [e] at ha <;> tauto
    linarith [(fact.2.2 hn).2 h]

/-- There is a winner for whom every donor in the profile simultaneously
reduces the budget. The donor need not be the winner's designated target. -/
theorem discount (hk : k + 2 = n) (hs : 3 ≤ S.card)
    (hg : ∀ w ∈ S, g w ∈ S ∧ g w ≠ w) :
    ∃ w ∈ S, ∃ B, Pack.Ticket σ S w 0.5 B 0 ∧ 2 * B ≤ 1 - cov σ w ∧
      ∀ a, Donor σ g a → B ≤ (1 - cov σ w) / 2 - pair σ a w / 6 := by
  obtain ⟨f,A,q,ok,h⟩ := plan hk (Donor σ g) σ
  obtain ⟨w,hw,tk⟩ := ticket hk hs (by decide : 0 < 6) ok
  have hn : ¬ Donor σ g w := by
    intro hd
    have t : Pack.Ticket σ S w (2/3) (2/3 * (1 - cov σ w)) 0 := by
      apply tk
      apply Pack.direct (fun i => ⟨(h w i).1,(h w i).2.1⟩)
      rw [cov,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
      exact mono σ fun i => (h w i).2.1
    unfold Donor at hd
    linarith only [hd,Pack.support t (hg w hw).1 (hg w hw).2.symm]
  let B := share σ (fee σ f w)
  refine ⟨w,hw,B,tk _ _ _ (Pack.direct (fun i =>
    ⟨(h w i).1,((h w i).2.2 hn).1⟩) le_rfl),?_,?_⟩
  · have hb : B ≤ 0.5 * (1 - cov σ w) := by
      rw [cov,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
      exact mono σ fun i => ((h w i).2.2 hn).1
    linarith
  intro a ha
  change B ≤ (1 - share σ (hit (listed σ.report) w)) / 2 -
    share σ (fun i => (1 - hit (listed σ.report) a i) * (1 - hit (listed σ.report) w i)) / 6
  rw [div_eq_inv_mul,div_eq_inv_mul,← avg_const (σ := σ) 1,← avg_sub,← avg_mul,← avg_mul,
    ← avg_sub]
  apply mono
  intro i
  simp only [avg_const]
  linarith only [((h w i).2.2 hn).2 a ha]

variable [NeZero n]

/-- Every crossing of the selected reference must be a strict composition
of two weak comparisons. -/
lemma strict_cross (hk : k + 2 = n) (hu : Core σ (4 / 3) S g) (ha : a ∈ S)
    (cross : Cross σ (4 / 3) g w a) (ht : cov σ w < 7 / 13)
    (limit : Donor σ g a → 3 / 13 < (1 - cov σ w) / 2 - pair σ a w / 6) :
    h σ a (g a) < step (4 / 3) (h σ (g a) w) := by
  by_contra! hs
  have q := (Fold.two_sources hk hu ha cross hs).1
  have e := (hu.2.1 a ha).2
  obtain ⟨haw,hbw,hwa,hwb⟩ := cross
  have htst : 1 ≤ test σ (4 / 3) a w := le_of_not_gt fun hh =>
    hwa.not_gt (AllSizes.weak_bound (by norm_num) hh)
  have hf := path_loss (by norm_num) e hbw haw htst hs
  have ho := Link.disjoint (σ := σ) (a := a) (b := g a) (c := w)
  have hl := floor_half hk hu ha
  have donor : Donor σ g a := by
    unfold Donor
    unfold step at hf
    linarith only [hf,ho,hl,hwa,hwb]
  linarith only [ht,q,limit donor]

def Narrow (σ : Profile k n) (w a b : Fin n) :=
  w ≠ a ∧ w ≠ b ∧ a ≠ b ∧
  19 / 37 < cov σ w ∧ cov σ w < 7 / 13 ∧
  step (4 / 3) (cov σ w) ≤ h σ a w ∧ h σ b w < step (4 / 3) (cov σ w) ∧
  pair σ b w ≤ h σ a b ∧ h σ a b < step (4 / 3) (h σ b w)

theorem obstruction (hk : k + 2 = n) (hu : Core σ (4 / 3) S g) :
    ∃ w ∈ S, ∃ a ∈ S, Narrow σ w a (g a) := by
  have ht : Bad σ (4 / 3) S := ⟨hu.1,fun w hw => ⟨_,hu.2.1 w hw⟩⟩
  obtain ⟨w,hw,B,tk,hm,disc⟩ := discount (σ := σ) (g := g) hk
    (Pairs.size_one (by norm_num) ht)
    (fun w hw => ⟨(hu.2.1 w hw).1,(Cycles.ne (by norm_num) (hu.2.1 w hw).2).symm⟩)
  obtain ⟨hb,hi,a,ha,cr,_⟩ := Fold.obstruction hk hu hw hm tk
  have fee := strict_cross hk hu ha cr hi (fun h => hb.trans_le (disc a h))
  have edge := (hu.2.1 a ha).2
  obtain ⟨hq,hp,_⟩ := expense hk (by norm_num) edge cr
  refine ⟨w,hw,a,ha,cr.1.symm,cr.2.1.symm,Cycles.ne (by norm_num) edge,?_,hi,
    cr.2.2.1,cr.2.2.2,hp,fee⟩
  have step' := cr.2.2.2
  unfold step at step' fee
  linarith only [hq,hp,fee,step']

theorem guarantee (hk : k + 2 = n) (hn : 5 ≤ n)
    (good : ∀ w a b, ¬ Narrow σ w a b) :
    ∃ w, distortion σ w ≤ ENNReal.ofReal (11 / 3) := by
  have ac (T) : ¬ Bad σ (4 / 3) T := by
    intro bad
    obtain ⟨U,g,hu⟩ := core_of_bad bad
    obtain ⟨w,_,a,_,h⟩ := obstruction hk hu
    exact good w a _ h
  obtain ⟨w,h⟩ := RingCut.winner σ hk hn (by norm_num : (4:ℝ)/3 ≤ 4/3) ac
  refine ⟨w,?_⟩
  rwa [← Biased.pointwise,show (11 / 3 : ℝ) = 1 + 2 * (4 / 3) by norm_num]

end TopKVoting.Quota
