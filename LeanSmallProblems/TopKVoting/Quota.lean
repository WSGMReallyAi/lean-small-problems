module

public import LeanSmallProblems.TopKVoting.Partners

/-! # Simultaneous budgets for last-place protection
Each copy of a ballot with two omissions charges exactly one of the two names.
The charge must use either an ordinary slot or an exceptional slot.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Quota
open Paper Polar Linear TwoOmissions Cycles Load

section Matching
variable {I C : Type} [Fintype I] [DecidableEq C]

def Fits (A : I → Finset C) (q : C → ℕ) (f : I → C) :=
  (∀ j, f j ∈ A j) ∧ ∀ c, (univ.filter fun j => f j = c).card ≤ q c

def Cut (A : I → Finset C) (q : C → ℕ) :=
  ∀ T : Finset C, (univ.filter fun j => A j ⊆ T).card ≤ ∑ c ∈ T, q c

theorem cut_iff (A : I → Finset C) (q : C → ℕ) :
    Cut A q ↔ ∃ f, Fits A q f := by
  classical
  constructor
  · intro h
    let slots (j : I) := (A j).sigma fun c => range (q c)
    have hall (U : Finset I) : U.card ≤ (U.biUnion slots).card := by
      let T := U.biUnion A
      have sub : U ⊆ univ.filter (fun j => A j ⊆ T) :=
        fun j hj => mem_filter.mpr ⟨mem_univ _,fun c hc => mem_biUnion.mpr ⟨j,hj,hc⟩⟩
      apply le_trans ((card_le_card sub).trans (h T))
      have inc : (T.sigma fun c => range (q c)) ⊆ U.biUnion slots := by
        intro x hx
        obtain ⟨hc,hk⟩ := mem_sigma.mp hx
        obtain ⟨j,hj,he⟩ := mem_biUnion.mp hc
        exact mem_biUnion.mpr ⟨j,hj,mem_sigma.mpr ⟨he,hk⟩⟩
      simpa only [card_sigma,card_range] using card_le_card inc
    obtain ⟨g,hg,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
    refine ⟨fun j => (g j).1,fun j => (mem_sigma.mp (ok j)).1,fun c => ?_⟩
    rw [← card_range (q c)]
    apply card_le_card_of_injOn (fun j => (g j).2)
    · intro j hj
      have he : (g j).1 = c := (mem_filter.mp hj).2
      rw [← he]
      exact (mem_sigma.mp (ok j)).2
    intro i hi j hj he
    apply hg
    exact Sigma.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) (heq_of_eq he)
  rintro ⟨f,ok,cap⟩ T
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) (s := univ.filter fun j => A j ⊆ T)
    (fun j hj => (mem_filter.mp hj).2 (ok j))]
  apply sum_le_sum
  intro c _
  exact le_trans (card_le_card fun j hj => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hj).2⟩) (cap c)

end Matching

variable {k n d : ℕ} {σ : Profile k n} {S : Finset (Fin n)}

abbrev Slot (n : ℕ) := Fin n × Bool
abbrev Copies (σ : Profile k n) (d : ℕ) := σ.voters × Fin d

/-- The ordinary labels available on each copy may be chosen asymmetrically. -/
def menu (σ : Profile k n) (A : Copies σ d → Finset (Fin n)) (j : Copies σ d) :=
  (univ : Finset (Slot n)).filter fun c =>
    c.1 ∈ missing σ j.1 ∧ (c.2 = true ∨ c.1 ∈ A j)

def quota (σ : Profile k n) (d : ℕ) (q : Slot n → ℕ) (w : Fin n) (e : Bool) : ℝ :=
  (q (w,e) : ℝ) / (Fintype.card σ.voters * (d : ℝ))

def fraction (f : Copies σ d → Slot n) (c : Slot n) (i : σ.voters) :=
  ((univ.filter fun j => f (i,j) = c).card : ℝ) / d

variable {A : Copies σ d → Finset (Fin n)} {q : Slot n → ℕ}
  {f : Copies σ d → Slot n} {p : Fin n → ℝ}

lemma fraction_mean (ok : Fits (menu σ A) q f) (w : Fin n) (e : Bool) :
    share σ (fraction (σ := σ) f (w,e)) ≤ quota σ d q w e := by
  classical
  have hc := ok.2 (w,e)
  rw [card_filter,Fintype.sum_prod_type] at hc
  unfold fraction share quota
  rw [← sum_div,div_div,mul_comm (d : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [card_filter]
  exact_mod_cast hc

lemma allow (hd : 0 < d)
    (lim : ∀ i w, ((univ.filter fun j => w ∈ A (i, j)).card : ℝ) ≤ p w * d)
    (ok : Fits (menu σ A) q f) (w : Fin n) :
    Pack.Allow σ w (fun i => fraction (σ := σ) f (w,false) i + fraction (σ := σ) f (w,true) i)
      (p w) (quota σ d q w false + quota σ d q w true) (quota σ d q w true) := by
  refine ⟨fraction (σ := σ) f (w,false),fraction (σ := σ) f (w,true),?_,
    by simpa using fraction_mean ok w false,fraction_mean ok w true⟩
  intro i
  unfold fraction
  refine ⟨by positivity,by positivity,le_rfl,?_⟩
  have use (j) (he : f (i,j) = (w,false)) : w ∈ missing σ i ∧ w ∈ A (i, j) := by
    have h := (mem_filter.mp (ok.1 (i,j))).2
    simpa [he] using h
  unfold hit
  split
  next h =>
    have hn (j) : f (i,j) ≠ (w,false) := fun e => mem_compl.mp (use j e).1 h
    simp [hn]
  next =>
    rw [sub_zero,mul_one,div_le_iff₀ (by positivity)]
    apply le_trans _ (lim i w)
    exact_mod_cast card_le_card (show (univ.filter fun j => f (i,j) = (w,false)) ⊆
      univ.filter fun j => w ∈ A (i, j) from fun j hj =>
        mem_filter.mpr ⟨mem_univ _,(use j (mem_filter.mp hj).2).2⟩)

def prio (σ : Profile k n) (f : Copies σ d → Slot n) (j : Copies σ d) (a : Fin n) :=
  2 * rank σ.report j.1 a + if (f j).1 = a then 0 else 1

lemma direction (hk : k + 2 = n) (ok : Fits (menu σ A) q f) (j : Copies σ d)
    {w b : Fin n} (he : prio σ f j w ≤ prio σ f j b) :
    (b = w ∨ Above (σ.report j.1) w b) ∨
    ((f j).1 = w ∧ w ∈ missing σ j.1 ∧ b ∈ missing σ j.1) := by
  by_cases h : b = w
  · exact .inl (.inl h)
  have hr : rank σ.report j.1 w ≤ rank σ.report j.1 b := by
    unfold prio at he; split_ifs at he <;> omega
  by_cases hw : w ∈ listed σ.report j.1
  · left; right
    by_contra hn
    exact ((lt_rank _).mpr (before hw (Ne.symm h) hn)).not_ge hr
  have hw' : w ∈ missing σ j.1 := mem_compl.mpr hw
  have hb : b ∈ missing σ j.1 :=
    mem_compl.mpr fun e => hw ((listed_iff _ _).mpr (hr.trans_lt ((listed_iff _ _).mp e)))
  have hsub : ({w,b} : Finset _) = missing σ j.1 := by
    apply eq_of_subset_of_card_le (insert_subset hw' (singleton_subset_iff.mpr hb))
    simp [missing_card σ hk,Ne.symm h]
  have hm : (f j).1 ∈ missing σ j.1 := (mem_filter.mp (ok.1 j)).2.1
  rw [← hsub,mem_insert,mem_singleton] at hm
  refine .inr ⟨hm.resolve_right ?_,hw',hb⟩
  intro e
  unfold prio at he
  have h₀ : k ≤ rank σ.report j.1 w := not_lt.mp (fun hr => hw ((listed_iff _ _).mpr hr))
  have h₁ : rank σ.report j.1 b ≤ k := by unfold rank; split <;> omega
  simp only [e,h,ite_false,ite_true] at he
  omega

lemma split_fees (σ : Profile k n) (hd : 0 < d) (f : Copies σ d → Slot n)
    (w : Fin n) (i : σ.voters) (r : ℝ) :
    (∑ j, if (f (i,j)).1 = w then r else 0) =
      (d : ℝ) * ((fraction (σ := σ) f (w,false) i + fraction (σ := σ) f (w,true) i) * r) := by
  have aux (j : Fin d) : (if (f (i,j)).1 = w then r else 0) =
      (if f (i,j) = (w,false) then r else 0) + (if f (i,j) = (w,true) then r else 0) := by
    cases h : f (i,j) with
    | mk a e => cases e <;> simp
  simp only [aux,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,fraction]
  field_simp

/-- One allocation, one veto winner, all compatible choices of accounting parameters. -/
theorem ticket (hk : k + 2 = n) (hs : 3 ≤ S.card) (hd : 0 < d)
    (ok : Fits (menu σ A) q f) :
    ∃ w ∈ S, ∀ p B e, Pack.Allow σ w
      (fun i => fraction (σ := σ) f (w,false) i + fraction (σ := σ) f (w,true) i)
      p B e → Pack.Ticket σ S w p B e := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  choose g hg hmin using favorite σ (S := S) (by omega)
  obtain ⟨u,_,hv⟩ := veto (prio σ f) (fun j : Copies σ d => g j.1) univ univ rfl univ_nonempty
  let w := g u.1
  refine ⟨w,hg _,?_⟩
  intro p B e h x D Z V H X ha hx hu hz hm htop
  apply le_trans _ (Pack.allowance h V H X ha hx hu)
  have hb (j) : x (g j) ≤ D j := by
    obtain ⟨c,hc,hc'⟩ := htop j
    exact hc' _ (hg _) (hmin j _ hc)
  let G i := min X (H + V i)
  have bound : ∑ i : Copies σ d, (Z i.1 - if (f i).1 = w then G i.1 else 0) ≤
      ∑ j : Copies σ d, D j.1 := by
    apply hv
    intro i _ j _ hij
    rcases direction hk ok i hij with e|⟨eq,hw,hb'⟩
    · have nonneg : 0 ≤ if (f i).1 = w then G i.1 else 0 := by
        split
        · exact le_min (ha.trans hx) (add_nonneg ha (hu _))
        exact le_rfl
      exact (sub_le_self _ nonneg).trans ((hz _ _ (hg _) e).trans (hb _))
    rw [ite_eq_left eq,sub_le_iff_le_add,show G i.1 = min X (H + V i.1) from rfl,add_min]
    obtain ⟨h₁,h₂⟩ := hm _ _ _ (hg _) hw hb' (hb _)
    exact le_min h₁ h₂
  rw [sum_sub_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at bound
  have hh (i) := split_fees σ hd f w i (G i)
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at bound
  unfold share
  have hn : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  field_simp
  unfold G at bound
  apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) by positivity)
  linarith only [bound]

theorem simultaneous (hk : k + 2 = n) (hs : 3 ≤ S.card) (hd : 0 < d)
    (lim : ∀ i w, ((univ.filter fun j => w ∈ A (i, j)).card : ℝ) ≤ p w * d)
    (ok : Cut (menu σ A) q) :
    ∃ w ∈ S, Pack.Ticket σ S w (p w)
      (quota σ d q w false + quota σ d q w true) (quota σ d q w true) := by
  obtain ⟨f,hf⟩ := (cut_iff _ _).mp ok
  obtain ⟨w,hw,tk⟩ := ticket hk hs hd hf
  exact ⟨w,hw,tk _ _ _ (allow hd lim hf w)⟩

open Paths RingCut

/-- Sufficient tests for a half-rate ticket, allowing exceptional payments.
The comparisons are against a target designated before the matching. -/
def Safe (t h B e : ℝ) :=
  B < 1 - t - h ∨ 7 * B ≤ 1 ∨
  (e = 0 ∧ 2 * B ≤ 1 - t ∧ 13 * B ≤ 3) ∨
  (h ≤ t ∧ 1 + 8 * e ≤ 5 * h ∧ 2 + 8 * (B + e) ≤ 5 * (t + h) ∧
    10 + 8 * e ≤ 13 * (t + h))

lemma endpoints {t h B e X A U D Z : ℝ} (ht : 1 / 2 ≤ t) (he : 0 ≤ e)
    (ok : h ≤ t ∧ 1 + 8 * e ≤ 5 * h ∧ 2 + 8 * (B + e) ≤ 5 * (t + h) ∧
    10 + 8 * e ≤ 13 * (t + h))
    (hx : 0 ≤ X) (ha : 0 ≤ A) (hf : 4 / 3 * D < Z) (hg : X + U ≤ D + Z)
    (net : Z - D ≤ (B - e) * A + 0.5 * U + e * X)
    (hz : A * t + (X - A) * h ≤ X - Z)
    (cap : Z ≤ (1 - t) * A + t * (X - A) + (1 + 0.5) * U + e * (X - A)) : False := by
  rcases le_total (2 * A) X with h₁|h₁
  · linarith only [mul_le_mul_of_nonneg_right ok.2.1 (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_right ok.2.2.1 ha,hf,hg,net,hz]
  linarith only [mul_le_mul_of_nonneg_right ok.2.2.2 hx,
    mul_nonneg (sub_nonneg.mpr ok.1) (sub_nonneg.mpr h₁),
    mul_nonneg (show 0 ≤ 2*t-1 by linarith) (sub_nonneg.mpr h₁),
    mul_nonneg he (sub_nonneg.mpr h₁),cap,hz,hf,hg]

variable [NeZero n]

theorem reject {w c : Fin n} {B e : ℝ} (hc : c ∈ S) (ht : 1 / 2 ≤ cov σ w)
    (he : 0 ≤ e) (tk : Pack.Ticket σ S w 0.5 B e)
    (ok : Safe (cov σ w) (h σ w c) B e) : ¬ Edge σ (4 / 3) w c := by
  intro bad
  obtain ⟨v⟩ := witness (by norm_num) bad
  obtain ⟨hx,ha,_,hf,hg,hb,hn,hz,hs⟩ :=
    Pack.account_for tk hc (Cycles.ne (by norm_num) bad) v
  rcases ok with h|h|⟨rfl,hm,h⟩|h
  · exact h.not_ge hs
  · have hu : 0 ≤ share σ (fun i =>
        (1 - hit (listed σ.report) w i) * Biased.inversion (σ.report i) v.x) := by
      rw [← avg_const (σ := σ) 0]
      apply mono
      intro i
      apply mul_nonneg _ (le_max_left _ _)
      unfold hit; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_right h hx,hg,hb,hf,hu]
  · linarith only [Fold.mean_required ht hm tk hc bad,h]
  have cap := Pack.capped tk hc v
  dsimp only at cap
  apply endpoints ht he h hx ha hf hg hn hz
  rw [sub_sub_cancel]
  exact cap

def Budgeted (σ : Profile k n) (S : Finset (Fin n)) (g : Fin n → Fin n) :=
  ∃ (d : ℕ) (A : Copies σ d → Finset (Fin n)) (q : Slot n → ℕ),
    0 < d ∧ (∀ i w, ((univ.filter fun j => w ∈ A (i, j)).card : ℝ) ≤ 0.5 * d) ∧
    Cut (menu σ A) q ∧ ∀ w ∈ S, Safe (cov σ w) (h σ w (g w))
      (quota σ d q w false + quota σ d q w true) (quota σ d q w true)

theorem prune {g : Fin n → Fin n} (hk : k + 2 = n) (hs : 3 ≤ S.card)
    (hg : ∀ w ∈ S, g w ∈ S ∧ 1 / 2 ≤ cov σ w) (ok : Budgeted σ S g) :
    ∃ w ∈ S, ¬ Edge σ (4 / 3) w (g w) := by
  obtain ⟨d,A,q,hd,lim,cut,safe⟩ := ok
  obtain ⟨w,hw,tk⟩ := simultaneous (p := fun _ => 0.5) hk hs hd lim cut
  exact ⟨w,hw,reject (hg w hw).1 (hg w hw).2 (by unfold quota; positivity) tk (safe w hw)⟩

end TopKVoting.Quota
