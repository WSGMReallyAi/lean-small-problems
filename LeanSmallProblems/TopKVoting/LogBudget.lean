module

public import LeanSmallProblems.TopKVoting.Optimum
public import LeanSmallProblems.TopKVoting.Slots

/-! # A logarithmic budget for incomplete rankings

An attack with a distinguished minimum-mean name induces a distribution on
zero names. Scan the prefix in order. Each step pays for the logarithmic
increase of cumulative mass using that name's normalized loss.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.LogBudget
open Paper Biased Ballots Mixed TwoOmissions Cycles

lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a ≤ (b-a)/a := by
  rw [← log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
  exact log_le_sub_one_of_pos (by positivity)

/-- The reserve for the distinguished name. -/
lemma reserve {u τ p v : ℝ} (hu : 0 < u) (hl : 1 ≤ -log u)
    (ht : 0 < τ) (htu : τ ≤ u) (hp : 0 ≤ p)
    (hv : τ + p ≤ v) (hv' : v < 1) :
    -log v ≤ u * (-log u) * ((1-p)/τ) := by
  have h : 0 < v := by linarith
  have hs : τ * (-log τ) ≤ u * (-log u) := by
    have hh := (le_div_iff₀ ht).mp (tangent ht hu)
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr htu)]
  have ha : 0 ≤ 1-p := by linarith
  have h1 := (le_div_iff₀ h).mp (tangent h ht)
  have h2 := (le_div_iff₀ h).mp (tangent h one_pos)
  rw [log_one] at h2
  have hh : -log v ≤ (1-p) * (-log τ) := by
    apply le_of_mul_le_mul_right _ h
    nlinarith only [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hp,
      mul_nonneg ht.le hp,hv]
  apply hh.trans
  rw [← mul_div_assoc,le_div_iff₀ ht]
  nlinarith only [mul_le_mul_of_nonneg_right hs ha]

lemma rate {B g X Z p : ℝ} (hb : 1 ≤ B) (hx : g < X)
    (hz : Z ≤ p) (hp : 0 ≤ p) (hl : X - Z ≤ B) (hv : 1 - g / B + p < 1) :
    1 ≤ (1 - g / B + p) * ((X-Z)/(X-g)) := by
  have hb' : 0 < B := by linarith
  have he := div_mul_cancel₀ g hb'.ne'
  have hs : 0 ≤ g/B - p := by linarith
  rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < X-g)]
  nlinarith only [he,hz,mul_le_mul_of_nonneg_left hl hs,mul_le_mul_of_nonneg_right hb hp]

variable {k n : ℕ}

/-- Cumulative mass before position j. -/
def before (b : Report k n) (w : Fin n → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, if hi : i < k then w (b ⟨i,hi⟩) else 0

lemma step (b : Report k n) (w : Fin n → ℝ) (j : Fin k) :
    before b w (j.val+1) = before b w j.val + w (b j) := by
  simp [before,sum_range_succ,j.isLt]

lemma grows (b : Report k n) {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a) :
    Monotone (before b w) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) fun a _ _ => by
    split <;> [apply hw; exact le_rfl]

lemma prior (b : Report k n) {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a)
    {j : Fin k} {a : Fin n} (ha : Slots.early b j a) :
    w a ≤ before b w j.val := by
  obtain ⟨i,hi,rfl⟩ := ha
  have hz := grows b hw (Nat.zero_le i.val)
  simp only [before,range_zero,sum_empty] at hz
  have hs := grows b hw (show i.val+1 ≤ j.val from hi)
  rw [step] at hs
  exact le_trans (le_add_of_nonneg_left hz) hs

lemma telescope (b : Report k n) (f : ℕ → ℝ) (g : Fin n → ℝ)
    (h : ∀ j : Fin k, f (j.val+1) - f j.val ≤ g (b j)) (hg : ∀ a, 0 ≤ g a) :
    f k - f 0 ≤ ∑ a, g a := by
  rw [← sum_range_sub]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := g)
    (subset_univ (univ.map b)) (fun a _ _ => hg a))
  rw [sum_map,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ => h j

def weight (p : Fin n → ℝ) (d a : Fin n) := p a + if a = d then 1 else 0

def price (p : Fin n → ℝ) (d : Fin n) (u : ℝ) (a : Fin n) :=
  p a + if a = d then u * (-log u) else 0

lemma weight_nonneg {p : Fin n → ℝ} (hp : ∀ a, 0 ≤ p a) (d a : Fin n) :
    0 ≤ weight p d a := by
  unfold weight
  split <;> linarith [hp a]

lemma price_nonneg {p : Fin n → ℝ} (hp : ∀ a, 0 ≤ p a)
    {u : ℝ} (hu : 0 < u) (hl : 1 ≤ -log u) (d a : Fin n) :
    0 ≤ price p d u a := by
  exact add_nonneg (hp a) (by split <;> [exact mul_nonneg hu.le (by linarith);exact le_rfl])

/-- The log increase and the pointwise payments before adding the final reserve. -/
lemma ledger (b : Report k n) (d : Fin n) (X Z p : Fin n → ℝ)
    (u B g : ℝ) (hu : 0 < u) (hl : 1 ≤ -log u)
    (hb : 1 ≤ B) (hg : 0 ≤ g) (hg' : g < 1) (hu' : 1 - g ≤ u)
    (hp : ∀ a, 0 ≤ p a) (hx : ∀ a, 1 ≤ X a) (hd : X d = 1)
    (hz : ∀ a, Z a ≤ X a) (hi : ∀ a, X a - Z a ≤ B)
    (hpre : ∀ j : Fin k, ¬Slots.early b j d →
      Z (b j) ≤ before b (weight p d) j.val) :
    let v := fun j => 1-g/B + before b (weight p d) j
    let r := fun a => (X a-Z a)/(X a-g)
    log (min 1 (v k)) - log (1-g/B) ≤ ∑ a, price p d u a * r a ∧
      ∀ j : Fin k, v j.val < 1 → 1 ≤ v j.val * r (b j) := by
  let r (a) := (X a-Z a)/(X a-g)
  have hr (a) : 0 ≤ r a := div_nonneg (sub_nonneg.mpr (hz a)) (by linarith [hx a])
  have hb' : 0 < B := by linarith
  have hτ : 1-g ≤ 1-g/B := by
    have h := (div_le_iff₀ hb').mpr (show g ≤ g*B by nlinarith)
    linarith
  let w := weight p d
  have hw := weight_nonneg hp d
  let v j := 1-g/B + before b w j
  have h0 : v 0 = 1-g/B := by simp [v,before]
  have hm : Monotone v := fun _ _ h => add_le_add le_rfl (grows b hw h)
  have hv (j) : 0 < v j := by linarith [hm (Nat.zero_le j)]
  have hpos (j) : 0 ≤ before b w j := by
    have h := grows b hw (Nat.zero_le j)
    simpa [before,w] using h
  have small (j : Fin k) (hj : v j.val < 1) : Z (b j) ≤ before b w j.val := by
    apply hpre
    intro he
    have h := prior b hw he
    change weight p d d ≤ before b w j.val at h
    simp [weight] at h
    unfold v at hj
    linarith [hp d]
  have pay (j : Fin k) (hj : v j.val < 1) : 1 ≤ v j.val * r (b j) :=
    rate hb (by linarith [hx (b j)] : g < X (b j)) (small j hj)
      (hpos _) (hi _) hj
  let f j := log (min 1 (v j))
  have tel : f k - f 0 ≤ ∑ a, price p d u a * r a := by
    have hn (a) := mul_nonneg (price_nonneg hp hu hl d a) (hr a)
    apply telescope b f _ _ hn
    intro j
    by_cases hj : v j.val < 1
    · have hstep : v (j.val+1) = v j.val + w (b j) := by
        simp only [v,step,add_assoc]
      unfold f
      rw [min_eq_right hj.le]
      by_cases he : b j = d
      · have hlog := log_nonpos (le_min zero_le_one (hv _).le) (min_le_left 1 (v (j.val+1)))
        have he' := small j hj
        rw [he] at he' ⊢
        have hres := reserve hu hl (by linarith : 0 < 1-g) hu' (hpos j.val)
          (add_le_add_left hτ _ : 1-g + before b w j.val ≤ v j.val) hj
        have hl' : 0 ≤ u * -log u := mul_nonneg hu.le (by linarith)
        have hrd : (1-before b w j.val)/(1-g) ≤ r d := by
          simp only [r,hd]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        have ha : u * -log u ≤ price p d u d := by simp [price,hp d]
        linarith only [hlog,hres,mul_le_mul ha hrd (by
          apply div_nonneg <;> unfold v at hj <;> linarith) (hl'.trans ha)]
      · rw [show w (b j) = p (b j) by simp [w,weight,he]] at hstep
        rw [show price p d u (b j) = p (b j) by simp [price,he]]
        apply (tangent (hv _) (lt_min one_pos (hv (j.val+1)))).trans
        rw [div_le_iff₀ (hv _)]
        nlinarith only [hstep,min_le_right (1:ℝ) (v (j.val+1)),
          mul_le_mul_of_nonneg_left (pay j hj) (hp (b j))]
    · have hj' := (le_of_not_gt hj).trans (hm (Nat.le_succ _))
      simp only [f,min_eq_left (le_of_not_gt hj),min_eq_left hj',sub_self]
      exact hn _
  have hstart : f 0 = log (1-g/B) := by
    simp only [f,h0,min_eq_right (by linarith [div_nonneg hg hb'.le] : 1-g/B ≤ 1)]
  rw [hstart] at tel
  exact ⟨tel,pay⟩

lemma row (b : Report k n) (hk : 1 ≤ k) (d : Fin n) (X Z p : Fin n → ℝ)
    (u t c B g : ℝ) (hu : 0 < u) (hl : 1 ≤ -log u)
    (ht : 0 < t) (hc : 0 ≤ c) (htc : -log t ≤ 1 + c)
    (hb : 1 ≤ B) (hg : 0 ≤ g) (hg' : g < 1) (hu' : 1 - g ≤ u)
    (hp : ∀ a, 0 ≤ p a) (hx : ∀ a, 1 ≤ X a) (hd : X d = 1)
    (hz : ∀ a, Z a ≤ X a) (hi : ∀ a, X a - Z a ≤ B)
    (hpre : ∀ j : Fin k, ¬Slots.early b j d →
      Z (b j) ≤ before b (weight p d) j.val) :
    -log (1-g/B) ≤ c + ∑ a, (price p d u a + t/k) * ((X a - Z a)/(X a-g)) := by
  let r (a) := (X a-Z a)/(X a-g)
  have hr (a) : 0 ≤ r a := div_nonneg (sub_nonneg.mpr (hz a)) (by linarith [hx a])
  have hb' : 0 < B := by linarith
  have hτ : 1-g ≤ 1-g/B := by
    have h := (div_le_iff₀ hb').mpr (show g ≤ g*B by nlinarith)
    linarith
  let w := weight p d
  have hw := weight_nonneg hp d
  let v j := 1-g/B + before b w j
  have h0 : v 0 = 1-g/B := by simp [v,before]
  have hm : Monotone v := fun _ _ h => add_le_add le_rfl (grows b hw h)
  have hv (j) : 0 < v j := by linarith [hm (Nat.zero_le j)]
  let f j := log (min 1 (v j))
  obtain ⟨tel,pay⟩ := ledger b d X Z p u B g hu hl hb hg hg' hu' hp hx hd hz hi hpre
  change f k - log (1-g/B) ≤ ∑ a, price p d u a * r a at tel
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have endpay : -f k ≤ c + ∑ a, (t/k)*r a := by
    have ht' : 0 ≤ t/k := by positivity
    by_cases h : v k < 1
    · have hd' : 1 ≤ v k * ((∑ a, r a)/k) := by
        have hs : (k:ℝ) ≤ ∑ a, v k * r a := by
          apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun a => v k * r a)
            (subset_univ (univ.map b)) (fun a _ _ => mul_nonneg (hv _).le (hr a)))
          rw [sum_map]
          simpa using (sum_le_sum (s := univ) fun j _ =>
            (pay j ((hm (Fin.isLt j).le).trans_lt h)).trans
              (mul_le_mul_of_nonneg_right (hm (Fin.isLt j).le) (hr _)))
        rw [← mul_sum] at hs
        rw [← mul_div_assoc,le_div_iff₀ hk',one_mul]
        exact hs
      rw [← mul_sum,show t / (k:ℝ) * (∑ a, r a) = t * ((∑ a, r a)/k) by ring]
      simp only [f,min_eq_right h.le]
      have ht'' := (le_div_iff₀ (hv k)).mp (tangent (hv k) ht)
      apply le_of_mul_le_mul_right _ (hv k)
      nlinarith only [ht'',mul_le_mul_of_nonneg_left htc (hv k).le,
        mul_le_mul_of_nonneg_left hd' ht.le]
    · simp only [f,min_eq_left (le_of_not_gt h),log_one,neg_zero]
      exact add_nonneg hc (sum_nonneg fun a _ => mul_nonneg ht' (hr a))
  simp only [add_mul,sum_add_distrib]
  change _ ≤ c + ((∑ a, price p d u a * r a) + ∑ a, t/(k:ℝ) * r a)
  linarith

end TopKVoting.LogBudget
