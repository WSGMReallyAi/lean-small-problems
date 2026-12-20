module

public import LeanSmallProblems.TopKVoting.QuotaCut

/-! # Accounting for a simultaneous transfer along an arbitrary cycle -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Stride
open Paper Polar Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut RingCut
open Pack (Ticket Allow)

variable {k n : ℕ} {σ : Profile k n} {a b w : Fin n} {S : Finset (Fin n)}
  {g : Fin n → Fin n} {p B d : ℝ}

def L : ℝ := 1.34

lemma lo : 1.2 ≤ L := by norm_num [L]
lemma high : 4 / 3 ≤ L := by norm_num [L]

structure Ledger (t h p B d X A U D Z : ℝ) : Prop where
  floor : 0.507 ≤ t
  pos : 0 ≤ X
  left : 0 ≤ A
  right : A ≤ X
  fail : 1.34 * D < Z
  cost : X + U ≤ D + Z
  gross : Z - D ≤ B * X
  net : Z - D ≤ (B - d) * A + p * U + d * X
  suffix : A * t + (X - A) * h ≤ X - Z
  votes : 1 - t - h ≤ B
  cap : Z ≤ (1 - t) * A + t * (X - A) + (1 + p) * U + d * (X - A)

section
variable {t h X A U D Z : ℝ}

lemma large (f : Ledger t h p B d X A U D Z) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hb : (1 + 2.34 * p) * B + 1.34 * d ≤ 0.34 * (1 + p))
    (hB : 0 ≤ B) (big : X ≤ 2 * A) : False := by
  have hy : (1 - B) * X ≤ 2 * (X - Z) := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right f.votes (sub_nonneg.mpr f.right),
      mul_nonneg (show 0 ≤ 2 * t - 1 by linarith [f.floor]) (sub_nonneg.mpr big),
      mul_nonneg hB (sub_nonneg.mpr big)]
  have hc : 2 * Z ≤ X + 2 * (1 + p) * U + d * X := by
    linarith only [f.cap,mul_nonneg hd (sub_nonneg.mpr big),
      mul_nonneg (show 0 ≤ 2 * t - 1 by linarith [f.floor]) (sub_nonneg.mpr big)]
  linarith only [hc,mul_le_mul_of_nonneg_right hb f.pos,
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 1 + 2.34 * p by positivity),
    mul_le_mul_of_nonneg_left f.cost (show 0 ≤ 1 + p by positivity),
    mul_lt_mul_of_pos_left f.fail (show 0 < 1 + p by positivity)]

lemma small (f : Ledger t h p B d X A U D Z) (hp : 0 ≤ p)
    (hz : 0 ≤ 2.34 * p - 0.34)
    (hb : (1 + 2.34 * p) * B + 1.34 * d ≤ 0.34 * (1 + p))
    (hh : p - 0.34 + 1.34 * d ≤ (2.34 * p - 0.34) * h)
    (half : 2 * A ≤ X) : False := by
  have hy : (X - 2 * A) * h + A * (1 - B) ≤ X - Z := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right f.votes f.left]
  linarith only [mul_le_mul_of_nonneg_left hy hz,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr half),
    mul_le_mul_of_nonneg_right hb f.left,f.net,
    mul_le_mul_of_nonneg_left f.cost hp,
    mul_lt_mul_of_pos_left f.fail (show 0 < 1 + p by positivity)]

lemma donor (f : Ledger t h 0.53 B 0 X A U D Z)
    (hb : B = 0.53 * (1 - t)) (hn : 0 ≤ B) (hh : h ≤ 0.156) : False := by
  have b : B ≤ 0.176 := by linarith only [f.votes,hb,hh]
  rcases le_total X (2 * A) with big|half
  · exact large f (by norm_num) (by norm_num) (by linarith) hn big
  have hy : 0.51 * A + h * X ≤ X - Z := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right
      (show 0.51 ≤ t - h by linarith only [hb,f.votes,hh]) f.left]
  have hl : 0.47 * (Z - D) ≤ 0.53 * (h * X) := by
    linarith only [f.gross,mul_le_mul_of_nonneg_right
      (show 0.47 * B ≤ 0.53 * h by linarith only [f.votes,hb]) f.pos]
  linarith only [hl,hy,f.net,f.gross,f.cost,f.fail,f.pos,
    mul_le_mul_of_nonneg_right b f.pos,mul_le_mul_of_nonneg_right b f.left]

lemma middle (f : Ledger t h 0.47 B 0.01326 X A U D Z)
    (hb : B = 0.47 * (1 - t) + 0.01326) (hn : 0 ≤ B) (ht : 0.544 ≤ t) : False := by
  have cap : (1 + 2.34 * 0.47) * B + 1.34 * 0.01326 ≤ 0.34 * (1 + 0.47) := by
    linarith only [hb,ht]
  rcases le_total X (2 * A) with big|half
  · exact large f (by norm_num) (by norm_num) cap hn big
  by_cases hh : 0.195 ≤ h
  · exact small f (by norm_num) (by norm_num) cap (by linarith) half
  have b : B ≤ 0.198 := by linarith only [hb,f.votes,not_le.mp hh]
  have hy : 0.411 * A + h * X ≤ X - Z := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right
      (show 0.411 ≤ t - h by linarith only [hb,f.votes,not_le.mp hh]) f.left]
  have hl : 0.53 * (Z - D) ≤ 0.47 * (h * X) + 0.01326 * X := by
    linarith only [f.gross,mul_le_mul_of_nonneg_right
      (show 0.53 * B ≤ 0.47 * h + 0.01326 by linarith only [hb,f.votes]) f.pos]
  linarith only [hl,hy,f.net,f.cost,f.fail,half,f.pos,mul_le_mul_of_nonneg_right b f.left]

lemma protected_level (f : Ledger t h 0.5 B 0 X A U D Z)
    (hb : B ≤ 0.5 * (1 - t)) (hn : 0 ≤ B) (bmax : B ≤ 0.23502) : False := by
  have cap : (1 + 2.34 * 0.5) * B + 1.34 * 0 ≤ 0.34 * (1 + 0.5) := by linarith
  rcases le_total X (2 * A) with big|half
  · exact large f (by norm_num) (by norm_num) cap hn big
  by_cases hh : 0.194 ≤ h
  · exact small f (by norm_num) (by norm_num) cap (by linarith) half
  have b : B ≤ 0.194 := by linarith only [hb,f.votes,not_le.mp hh]
  have hy : 0.418 * A + h * X ≤ X - Z := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right
      (show 0.418 ≤ t - h by linarith only [hb,f.votes,not_le.mp hh]) f.left]
  have hl : Z - D ≤ h * X :=
    f.gross.trans (mul_le_mul_of_nonneg_right (by linarith only [hb,f.votes]) f.pos)
  linarith only [hl,hy,f.net,f.gross,f.cost,f.fail,f.pos,
    mul_le_mul_of_nonneg_right b f.pos,mul_le_mul_of_nonneg_right b f.left]

end

variable [NeZero n]

lemma ledger (hb : g w ∈ S) (e : Edge σ L w (g w)) (hf : 0.507 ≤ cov σ w)
    (ht : Ticket σ S w p B d) :
    ∃ X A U D Z, Ledger (cov σ w) (Paths.h σ w (g w)) p B d X A U D Z := by
  obtain ⟨v⟩ := witness lo e
  obtain ⟨hx,ha,hax,hh,hg,he,hb',hz,hs⟩ :=
    Pack.account_for ht hb (Cycles.ne lo e) v
  have hcap := Pack.capped ht hb v
  dsimp only at hcap
  refine ⟨_,_,_,_,_,hf,hx,ha,hax,hh,hg,he,hb',hz,hs,?_⟩
  rw [sub_sub_cancel]
  exact hcap

lemma floor_bound (hk : k + 2 = n) (hu : Core σ L S g) (ha : a ∈ S) :
    0.507 < cov σ a := by
  obtain ⟨c,hc,hmin⟩ := exists_min_image S (cov σ) hu.1
  by_contra! hn
  have hl : Bridge.light L (cov σ c) := by
    unfold Bridge.light L
    refine ⟨?_,?_,?_⟩ <;> linarith [hmin a ha]
  obtain ⟨b,hb,_,hbc,hb',he⟩ := crossing lo hu hc hl.2.2
  exact hb'.not_gt (Bridge.propagate hk lo (Bridge.of_light
    (by norm_num [L]) hl) (hmin b hb) (hu.2.1 b hb).2 hbc he)

omit [NeZero n] in
lemma flip_pair (σ : Profile k n) (a b : Fin n) : pair σ a b = pair σ b a := by
  unfold pair Twelve.missed
  simp only [mul_comm]

omit [NeZero n] in
lemma directions (σ : Profile k n) (e : a ≠ b) :
    1 ≤ h σ a b + h σ b a + pair σ a b := by
  change 1 ≤ share σ (Paths.cmp σ a b) + share σ (Paths.cmp σ b a) +
    share σ (fun i => (1 - hit (listed σ.report) a i) * (1 - hit (listed σ.report) b i))
  rw [← avg_add,← avg_add,← avg_const (σ := σ) 1]
  apply mono
  intro i
  simp only [avg_const]
  unfold Paths.cmp hit
  by_cases ha : a ∈ listed σ.report i
  · rcases or_iff_not_imp_left.mpr (before ha e) with hh|hh <;> split_ifs <;> simp_all
  by_cases hb : b ∈ listed σ.report i
  · rcases or_iff_not_imp_left.mpr (before hb e.symm) with hh|hh <;> split_ifs <;> simp_all
  simp only [ha,hb,ite_false]
  split_ifs <;> norm_num

omit [NeZero n] in
lemma revscore (σ : Profile k n) (a b : Fin n) :
    h σ a b + L * (1 - h σ b a) ≤ test σ L a b := by
  rw [← avg_const (σ := σ) 1,h,h,← avg_sub,← avg_mul,← avg_add]
  apply mono
  intro i
  unfold price Paths.cmp L
  split_ifs <;> norm_num

/-- A request is directed from the paying intermediary b to the beneficiary w. -/
def Request (σ : Profile k n) (g : Fin n → Fin n) (b w : Fin n) :=
  ∃ a, g a = b ∧ a ≠ b ∧ a ≠ w ∧ b ≠ w ∧ h σ a b ≤ 0.156 ∧
    0.099 < pair σ b w ∧ 0.3 < h σ b w ∧ h σ b w < 0.38 ∧ 0.44 < h σ w b

def Active (σ : Profile k n) (g : Fin n → Fin n) (b : Fin n) :=
  ∃ w, Request σ g b w

lemma back (hu : Core σ L S g) (hw : w ∈ S) (ht : cov σ w ≤ 0.544)
    (hs : 0.22 ≤ h σ w (g w)) : ∃ a ∈ S, Cross σ L g w a := by
  apply start_cross lo hu hw
  have he := AllSizes.weak_edge (by norm_num [L]) (hu.2.1 w hw).2
  have hp := revscore σ w (g w)
  unfold step L at *
  linarith only [he,hp,hs,ht]

/-- Extra payments would force a second omission partner if b were too thin. -/
lemma active_floor (hk : k + 2 = n) (hu : Core σ L S g) (hb : b ∈ S)
    (ac : Active σ g b)
    (support : 1 - cov σ b - h σ b (g b) ≤ 0.47 * (1 - cov σ b) + 0.01326) :
    0.544 ≤ cov σ b := by
  by_contra! ht
  obtain ⟨w,a,_,hab,haw,hbw,small,Q,_,_,hw⟩ := ac
  obtain ⟨x,hx,cross⟩ := back hu hb ht.le (by linarith)
  obtain ⟨q,upper,cases⟩ := expense hk lo (hu.2.1 x hx).2 cross
  have cheap : h σ x (g x) < 0.23 := by
    have low := floor_bound hk hu hx
    unfold step L at cases
    rcases cases with hh|hh <;> linarith
  have ne : a ≠ g x := by
    intro he
    rw [← he] at upper cheap
    linarith [Bridge.joint (σ := σ) hab]
  have nw : w ≠ g x := by
    intro he
    have hh := cross.2.2.2
    rw [← he] at hh
    unfold step L at hh
    linarith
  have two := double_charge (σ := σ) hk hab haw ne hbw cross.2.1.symm nw
  rw [flip_pair σ b (g x)] at two
  unfold L at q
  linarith only [q,two,small,Q,ht]

/-- At the final winner, either the source or its successor can pay. -/
lemma sources (hk : k + 2 = n) (hu : Core σ L S g) (hw : w ∈ S)
    (ht : cov σ w < 0.52996) (hs : 0.22 ≤ h σ w (g w)) :
    (∃ a, Quota.Donor σ g a ∧ a ≠ w ∧
      (1 - cov σ w) / 2 - 0.125 * pair σ a w ≤ 0.23502) ∨
    (∃ b, Request σ g b w ∧
      (1 - cov σ w) / 2 - 0.055 * pair σ b w ≤ 0.23502) := by
  obtain ⟨a,ha,cr⟩ := back hu hw (by linarith) hs
  have ed := (hu.2.1 a ha).2
  obtain ⟨q,qp,_⟩ := expense hk lo ed cr
  obtain ⟨haw,hbw,hi,low⟩ := cr
  have hh := Bridge.joint (σ := σ) hbw
  by_cases cheap : h σ a (g a) < step L (h σ (g a) w)
  · right
    have hd := directions σ hbw
    unfold step L at cheap hi low
    unfold L at q
    refine ⟨g a,⟨a,rfl,Cycles.ne lo ed,haw,hbw,?_⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
    · linarith
  left
  have htst : 1 ≤ test σ L a w := le_of_not_gt fun hh =>
    hi.not_gt (AllSizes.weak_bound (by norm_num [L]) hh)
  have hf := path_loss lo ed hbw haw htst (le_of_not_gt cheap)
  have ho := Link.disjoint (σ := σ) (a := a) (b := g a) (c := w)
  have hl := floor_bound hk hu ha
  have hlow := floor_bound hk hu hw
  have hj := Bridge.joint (σ := σ) haw
  unfold step L at hi low hf
  unfold L at q
  refine ⟨a,?_,haw,?_⟩
  · unfold Quota.Donor
    linarith
  linarith

end TopKVoting.Stride
