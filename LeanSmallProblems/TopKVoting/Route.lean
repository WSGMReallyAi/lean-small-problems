module

public import LeanSmallProblems.TopKVoting.Column
public import LeanSmallProblems.TopKVoting.All

/-! # A quantitative discount for paths through ballots containing every forced zero -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Route
open Column Paper Linear Biased TwoOmissions Cycles Joint Pairs

variable {k n : ℕ} {σ : Profile k n} {w a b c : Fin n} {L p : ℝ}
  {Z : Finset (Fin n)} {x : Fin n → ℝ} {d : ℕ}

open Classical in
def mark (σ : Profile k n) (Z : Finset (Fin n)) (a b : Fin n) (i : σ.voters) : ℝ :=
  if Z ⊆ listed σ.report i ∧ Above (σ.report i) a b then 1 else 0

def freq (σ : Profile k n) (Z : Finset (Fin n)) (a b : Fin n) :=
  share σ (mark σ Z a b)

inductive Chain (σ : Profile k n) (Z : Finset (Fin n)) (p : ℝ) (a : Fin n) :
    Fin n → ℕ → Prop
  | start : Chain σ Z p a a 0
  | next {b c : Fin n} {d : ℕ} : Chain σ Z p a b d → p ≤ freq σ Z b c → Chain σ Z p a c (d + 1)

variable [NeZero n]

/-- Reserve an arbitrary fraction of each full ballot's inversion payment.
Only the reserved mass listing the winner costs any first-test slack. -/
theorem rebate (hl : 0 ≤ L) (hx : Legal Z x)
    (g : σ.voters → ℝ) (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, g i ≤ 1)
    (hs : ∀ i, 0 < g i → Z ⊆ listed σ.report i)
    (hb : secondCost σ L w Z + (1 + L) * share σ (fun i => g i * hit (listed σ.report) w i)
      ≤ firstCost σ L w) :
    margin σ L w x + L * share σ (fun i => g i * inversion (σ.report i) x) ≤
      (1 - secondCost σ L w Z) * x w := by
  obtain ⟨M,_,hm,hi⟩ := rows hl hx σ w
  have hh (i : σ.voters) :
      (x w - M) * ((1 + L) * hit (listed σ.report) w i) + M * fee σ w L Z i +
        L * (g i * inversion (σ.report i) x) -
        (x w - M) * ((1 + L) * (g i * hit (listed σ.report) w i)) ≤
      x w - (suffix (σ.report i) x w - L * inversion (σ.report i) x) := by
    rcases (hg i).eq_or_lt with h|h
    · simpa [← h] using hi i
    have hf : fee σ w L Z i = 0 := ite_eq_right fun e => (misses i).mp e (hs i h)
    have hv := hi i
    rw [hf] at hv ⊢
    have h1 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hu i))
    have h2 := mul_le_mul_of_nonneg_left
      (suffix_le (x := x) (b := σ.report i) (w := w) (Or.inl rfl)) (hg i)
    linarith only [h1,h2]
  have he := TwoOmissions.mono σ hh
  simp only [avg_sub,avg_add,avg_mul,avg_const] at he
  unfold firstCost cov secondCost at hb
  unfold margin secondCost
  rw [avg_sub,avg_mul]
  linarith only [he,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hm)]

/-- The same p can be used on every edge of a path. -/
lemma step (hl : 0 ≤ L) (hx : Legal Z x) (hp : 0 ≤ p) (he : p ≤ freq σ Z a b)
    (hb : secondCost σ L w Z + (1 + L) * p ≤ firstCost σ L w) :
    L * p * (x a - x b) ≤ (1 - secondCost σ L w Z) * x w - margin σ L w x := by
  by_cases hn : p = 0
  · have h := Column.upper (σ := σ) (w := w) hl hx
    rw [hn,mul_zero,add_zero] at hb
    rw [bound,min_eq_right hb] at h
    simpa [hn] using sub_nonneg.mpr h
  have hq : 0 < freq σ Z a b := (lt_of_le_of_ne hp (Ne.symm hn)).trans_le he
  let g (i : σ.voters) := (p / freq σ Z a b) * mark σ Z a b i
  have h0 : 0 ≤ p / freq σ Z a b := div_nonneg hp hq.le
  have h1 : p / freq σ Z a b ≤ 1 := (div_le_one hq).mpr he
  have hg (i) : 0 ≤ g i := by unfold g mark; split <;> simp [h0]
  have hu (i) : g i ≤ 1 := by unfold g mark; split <;> simp [h1]
  have hs (i) (h : 0 < g i) : Z ⊆ listed σ.report i ∧ Above (σ.report i) a b := by
    by_contra hh
    simp [g,mark,hh] at h
  have ht : share σ g = p := by
    unfold g
    rw [avg_mul]
    exact div_mul_cancel₀ _ hq.ne'
  have hc : share σ (fun i => g i * hit (listed σ.report) w i) ≤ p := by
    rw [← ht]
    apply TwoOmissions.mono
    intro i
    unfold hit
    split <;> simp [hg]
  have hd := rebate hl hx g hg hu (fun i h => (hs i h).1)
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1 + L))).trans hb)
  have hpay : (x a - x b) * p ≤ share σ (fun i => g i * inversion (σ.report i) x) := by
    rw [← ht,← avg_mul]
    apply TwoOmissions.mono
    intro i
    rw [mul_comm]
    rcases (hg i).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (inversion_ge (hs i h).2) (hg i)
  linarith only [hd,mul_le_mul_of_nonneg_left hpay hl]

theorem path (hl : 0 ≤ L) (hx : Legal Z x) (hp : 0 ≤ p)
    (hb : secondCost σ L w Z + (1 + L) * p ≤ firstCost σ L w)
    (h : Chain σ Z p a b d) :
    L * p * (x a - x b) ≤ d * ((1 - secondCost σ L w Z) * x w - margin σ L w x) := by
  induction h with
  | start => simp
  | next _ he ih =>
    push_cast
    linarith only [ih,step hl hx hp he hb]

/-- A sufficient condition for a fixed ordered winner, without reordering. -/
theorem safety (hl : 0 ≤ L) (hp : 0 ≤ p)
    (hb : secondCost σ L w Z + (1 + L) * p ≤ firstCost σ L w)
    (h : Chain σ Z p w b d) (hz : b ∈ Z) (hd : 0 < d)
    (ht : d * (1 - secondCost σ L w Z) ≤ L * p)
    (hx : Legal Z x) : value σ x w ≤ ENNReal.ofReal (1 + 2 * L) := by
  have he := path hl hx hp hb h
  rw [hx.2 b hz,sub_zero] at he
  apply (Joint.test hl hx.1).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right ht (hx.1 w)]

/-- A sufficient test per potential zero. The order of each ballot is fixed. -/
def Checked (σ : Profile k n) (L : ℝ) (w c : Fin n) :=
  1 ≤ Paths.test σ L w c ∨
  ∃ (p : ℝ) (d : ℕ), 0 ≤ p ∧ 0 < d ∧ Chain σ {c} p w c d ∧
    secondCost σ L w {c} + (1 + L) * p ≤ firstCost σ L w ∧
    d * (1 - secondCost σ L w {c}) ≤ L * p

theorem guarantee (hl : 1 ≤ L) (hw : High σ L w)
    (h : ∀ c ≠ w, Checked σ L w c) :
    distortion σ w ≤ ENNReal.ofReal (1 + 2 * L) := by
  rw [← Biased.pointwise]
  simp only [worst,iSup_le_iff]
  rintro x hx ⟨b,hb⟩
  by_contra! hv
  have he : Edge σ L w b := ⟨hw,x,hx,hb,hv⟩
  rcases h b (Pairs.edge_ne hl he).symm with ht|⟨p,d,hp,hd,chain,hc,ht⟩
  · exact (AllSizes.weak_edge hl he).not_ge ht
  exact hv.not_ge (safety (by linarith) hp hc chain (mem_singleton_self b) hd ht
    ⟨hx,by simpa⟩)

omit [NeZero n] in
/-- A two-step certificate at distortion 3.4, even below the direct
comparison cutoff. -/
theorem two_steps
    (ha : 1.32 ≤ firstCost σ 1.2 w) (hb : secondCost σ 1.2 w {c} = 0.88)
    (h₁ : 0.2 ≤ freq σ {c} w a) (h₂ : 0.2 ≤ freq σ {c} a c) :
    Checked σ 1.2 w c := by
  right
  refine ⟨0.2,2,by norm_num,by norm_num,.next (.next .start h₁) h₂,?_,?_⟩
  · linarith
  · rw [hb]; norm_num

end TopKVoting.Route
