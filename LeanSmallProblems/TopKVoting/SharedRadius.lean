module

public import LeanSmallProblems.TopKVoting.LogBudget

/-! # Common radii across ballots in a randomized lower certificate -/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.SharedRadius

variable {V A S : Type*} [Fintype V] [Fintype S]

/-- A positive excess forces every zero name to occur before the witness.
The same radius function is used at the first position and at the witness. -/
lemma forced {x : A → ℝ} {I : ℝ} {a b : A} (h : I < x a) (hz : x b = 0)
    (hdrop : x a - x b ≤ I) : False := by linarith

/-- The maximum part of the reference mass that can be used with a positive
first radius. This estimate also works when the reference radius is zero. -/
lemma spread {d x f I δ : ℝ} (hd : 0 ≤ d) (hf : f ≤ I) (hx : x - f ≤ δ * d)
    (hδ : 0 ≤ δ) : max 0 (x - I) ≤ δ * d :=
  max_le (mul_nonneg hδ hd) (by linarith)

/-- For one world, all rows carrying its shared part list each other's first
names. Their mass is at most each such row's slack divided by the loss floor. -/
lemma collision (w e : V → ℝ) (first : V → A) (loss : V → A → ℝ) (gap : A → ℝ)
    (T : Finset V) {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 < e i)
    (hl : ∀ i a, 0 ≤ loss i a)
    (hg : ∀ a, ∑ i, w i * loss i a ≤ gap a)
    (hf : ∀ i, gap (first i) ≤ e i)
    (ht : ∀ i ∈ T, ∀ j ∈ T, c ≤ loss j (first i)) :
    c * (∑ i ∈ T, w i / e i) ≤ 1 := by
  let b := ∑ i ∈ T, w i
  have hb : 0 ≤ b := sum_nonneg fun i _ => hw i
  have h (i) (hi : i ∈ T) : c * b ≤ e i := by
    unfold b
    rw [mul_sum]
    apply le_trans _ ((hg _).trans (hf i))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun j _ _ => mul_nonneg (hw j) (hl j (first i))))
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact
      mul_le_mul_of_nonneg_left (ht i hi j hj) (hw j)
  rcases hb.eq_or_lt with hb | hb
  · have hz (i) (hi : i ∈ T) : w i = 0 := le_antisymm
      ((single_le_sum (f := w) (fun j _ => hw j) hi).trans hb.ge) (hw i)
    rw [sum_eq_zero fun i hi => by rw [hz i hi,zero_div],mul_zero]
    exact zero_le_one
  apply le_of_mul_le_mul_left _ hb
  rw [mul_one, mul_left_comm, mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc,← mul_div_assoc, div_le_iff₀ (he i),mul_comm (w i)]
  exact mul_le_mul_of_nonneg_right (h i hi) (hw i)

/-- Summing a shared budget over worlds, with arbitrary overlapping supports. -/
lemma pool [DecidableEq V] (w e : V → ℝ) (p : S → ℝ) (T : S → Finset V)
    {c : ℝ} (hp : ∀ s, 0 ≤ p s)
    (h : ∀ s, c * (∑ i ∈ T s, w i / e i) ≤ 1) :
    c * (∑ i, w i * ((∑ s, if i ∈ T s then p s else 0) / e i)) ≤ ∑ s, p s := by
  classical
  simp only [sum_div,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  apply le_trans _ (mul_le_of_le_one_right (hp s) (h s))
  conv_rhs => rw [mul_sum,mul_sum,← show univ.filter (· ∈ T s) = T s by ext; simp, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split <;> exact le_of_eq (by ring)

/-- A supporting-line form of Jensen for an unnormalized positive measure. -/
lemma logs (w f : V → ℝ) {h b : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = h) (hf : ∀ i, 0 < f i)
    (hm : ∑ i, w i * f i ≤ b) :
    ∑ i, w i * log (f i) ≤ h * log (b / h) := by
  have hp := div_pos hb hh
  have hh' := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (LogBudget.tangent hp (hf i)) (hw i)
  simp only [mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, hs] at hh'
  rw [mul_div_cancel_left₀ _ hh.ne'] at hh'
  exact sub_nonpos.mp (hh'.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le))

/-- Finite interpolation. U bounds the total row slack, c is the loss floor,
h the retained mass, y the reporting fraction and D the residual price. -/
theorem interpolate (w e q s : V → ℝ) {h U c y D : ℝ}
    (hh : 0 < h) (hu : 0 < U) (hc : 0 < c) (hy : 0 < y) (hd : D ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = h)
    (he : ∀ i, 0 < e i) (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ s i)
    (hm : ∑ i, w i * e i ≤ U)
    (hend : ∑ i, w i * (1 / (e i + q i)) ≤ 1 / (c * y))
    (hshare : c * (∑ i, w i * (s i / e i)) ≤ 1 - D)
    (hrest : c * (∑ i, w i * log ((e i + q i) / (e i + s i))) ≤ D) :
    log (c * y * h ^ 2 / U) ≤ log (1 + (1 - D) / (c * h)) + D / (c * h) := by
  have h1 := logs w e hh hu hw hs he hm
  have hp (i) := add_pos_of_pos_of_nonneg (he i) (hq i)
  have hp' (i) := add_pos_of_pos_of_nonneg (he i) (ha i)
  have h2 := logs w _ hh (by positivity : 0 < 1/(c*y)) hw hs
    (fun i => one_div_pos.mpr (hp i)) hend
  have hh' : ∑ i, w i * ((e i + s i)/e i) ≤ h+(1-D)/c := by
    simp only [add_div,div_self (he _).ne',mul_add,mul_one,sum_add_distrib,hs]
    exact add_le_add le_rfl ((le_div_iff₀ hc).mpr (by rwa [mul_comm]))
  have h3 := logs w _ hh (add_pos_of_pos_of_nonneg hh
    (div_nonneg (sub_nonneg.mpr hd) hc.le)) hw hs (fun i => div_pos (hp' i) (he i)) hh'
  have h4 := (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans hrest)
  have hz := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
  simp only [← sum_add_distrib, ← mul_add] at hz
  have ht (i) : log (e i) + log (1/(e i+q i)) +
      (log ((e i+s i)/e i) + log ((e i+q i)/(e i+s i))) = 0 := by
    rw [log_div one_ne_zero (hp i).ne',log_one, log_div (hp' i).ne' (he i).ne',
      log_div (hp i).ne' (hp' i).ne']
    ring
  simp only [ht,mul_zero,sum_const_zero] at hz
  rw [show (h+(1-D)/c)/h = 1+(1-D)/(c*h) by field_simp] at hz
  have heq : log (c*y*h^2/U) = -(log (U/h)+log (1/(c*y)/h)) := by
    rw [← log_mul (by positivity) (by positivity),← log_inv]
    congr 1
    field_simp
  rw [heq,show D/(c*h) = D/c/h by ring]
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add,mul_div_cancel₀ _ hh.ne']
  linarith

open Paper Biased TwoOmissions Ballots LogBudget Mixed

variable {k n : ℕ} [NeZero n]

/-- A layer above the cutoff forces every name at or below it into
the prefix of this row, including first names from other rows. -/
lemma common (b : Report k n) (x : Attack n) (j : Fin k) {r : ℝ}
    (h : r < x.val (b j) - inversion b x.val)
    {a : Fin n} (ha : x.val a ≤ r) : Slots.early b j a := by
  by_contra hn
  have h₁ := suffix_le (x := x.val) (Slots.tail b j a hn)
  have h₂ := suffix_gap (x := x.val) (w := b j) b
  linarith

/-- If the radius vector has a single positive level, the cutoff is zero.
There is no restriction on the number of zero names. -/
lemma binary (b : Report k n) (x : Attack n) (j f : Fin k) (hf : f.val = 0)
    {H : ℝ} (h : ∀ a, x.val a = 0 ∨ x.val a = H) :
    min (x.val (b f)) (x.val (b j) - inversion b x.val) ≤ 0 := by
  obtain ⟨o,ho⟩ := x.property.2
  have hh : x.val (b f) ≤ inversion b x.val := by
    by_contra! hh
    obtain ⟨t,ht,_⟩ := common b x f (sub_pos.mpr hh) ho.le
    exact (Nat.not_lt_zero _ ((show t.val < f.val from ht).trans_eq hf))
  rcases h (b f) with h₁|h₁
  · exact min_le_of_left_le h₁.le
  apply min_le_of_right_le
  rcases h (b j) with h₂|h₂ <;> linarith [x.property.1 (b f)]

/-- Per-world splitting, prior to summing the worlds. The cutoff r is
the maximum over rows of min(first radius, positive excess). -/
lemma split_slot (b : Report k n) (x : Attack n) (j : Fin k) (d o : Fin n)
    (hd : ¬Slots.early b j d) (ho : x.val o = 0)
    {r : ℝ} (hr' : r ≤ x.val d)
    (T : Prop) [Decidable T] [Decidable (Slots.early b j o)]
    (ht : r < x.val (b j) - inversion b x.val → T) :
    x.val (b j) - inversion b x.val ≤
      (if T then x.val d - r else 0) + (if Slots.early b j o then r else 0) := by
  have h₁ := suffix_le (x := x.val) (Slots.tail b j d hd)
  have h₂ := suffix_gap (x := x.val) (w := b j) b
  by_cases he : Slots.early b j o
  · rw [ite_eq_left he]
    split
    · linarith
    next hn => simpa using not_lt.mp (mt ht hn)
  rw [ite_eq_right he]
  have h₃ := suffix_le (x := x.val) (Slots.tail b j o he)
  split <;> linarith

omit [NeZero n] in
/-- Logarithmic cost of the residual, plus the end-of-ballot bound. -/
lemma residual (b : Report k n) (p loss gap : Fin n → ℝ) {e s c : ℝ}
    (he : 0 < e) (hs : 0 ≤ s) (hc : 0 ≤ c) (hp : ∀ a, 0 ≤ p a)
    (hl : ∀ a, 0 ≤ loss a) (hg : ∀ a, 0 < gap a)
    (hf : ∀ j, c ≤ loss (b j))
    (hslot : ∀ j : Fin k, gap (b j) ≤ e + s + before b p j.val) :
    c * log ((e + (s + before b p k)) / (e + s)) ≤
        ∑ a, p a * (loss a / gap a) ∧
    (k : ℝ) * (c / (e + (s + before b p k))) ≤ ∑ a, loss a / gap a := by
  let v j := e + s + before b p j
  have hv : Monotone v := fun _ _ h => add_le_add le_rfl (grows b hp h)
  have h0 : v 0 = e+s := by simp [v,before]
  have hv' (j) : 0 < v j := by
    have h := hv (Nat.zero_le j)
    rw [h0] at h
    linarith
  have hr (a) := div_nonneg (hl a) (hg a).le
  have ht (j : Fin k) : c/v j.val ≤ loss (b j) / gap (b j) :=
    (div_le_div_of_nonneg_left hc (hg _) (hslot j)).trans
      (div_le_div_of_nonneg_right (hf j) (hg _).le)
  rw [← add_assoc,show e+s+before b p k = v k from rfl]
  constructor
  · rw [log_div (hv' _).ne' (by positivity),mul_sub,← h0]
    apply telescope b (fun j => c * log (v j)) _ _ (fun a => mul_nonneg (hp a) (hr a))
    intro j
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (tangent (hv' _) (hv' _)) hc).trans
    rw [show v (j.val+1) - v j.val = p (b j) by simp [v,step,add_assoc],
      show c*(p (b j)/v j.val) = p (b j)*(c/v j.val) by ring]
    exact mul_le_mul_of_nonneg_left (ht j) (hp _)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun a => loss a / gap a)
      (subset_univ (univ.map b)) (fun a _ _ => hr a))
    rw [sum_map]
    simpa using (sum_le_sum (s := univ) fun j _ =>
      (div_le_div_of_nonneg_left hc (hv' j.val) (hv j.isLt.le)).trans (ht j))

omit [NeZero n] in
/-- Stop the scan once the reference mass reaches θ. The extra price of d
can be just θ, as this scan has no cost beyond the cutoff. -/
lemma truncate (b : Report k n) (p loss gap : Fin n → ℝ) {e θ : ℝ}
    (he : 0 < e) (ht : 0 < θ) (ht' : θ < 1) (hp : ∀ a, 0 ≤ p a)
    (hl : ∀ a, 0 ≤ loss a) (hg : ∀ a, 0 < gap a)
    (hf : ∀ j : Fin k, before b p j.val < θ →
      1 - θ ≤ loss (b j) ∧ gap (b j) ≤ e + before b p j.val) :
    (1 - θ) * log ((e + min θ (before b p k)) / e) ≤
      ∑ a, p a * (loss a / gap a) := by
  let v j := e + min θ (before b p j)
  have h0 : v 0 = e := by simp [v,before,ht.le]
  have hv (j) : 0 < v j := by
    have h := grows b hp (Nat.zero_le j)
    simp only [before,range_zero,sum_empty] at h
    exact add_pos_of_pos_of_nonneg he (le_min ht.le h)
  have hn (a) := mul_nonneg (hp a) (div_nonneg (hl a) (hg a).le)
  change (1-θ) * log (v k/e) ≤ _
  rw [log_div (hv k).ne' he.ne',mul_sub]
  conv_lhs => rhs; rw [← h0]
  apply telescope b (fun j => (1-θ) * log (v j)) _ _ hn
  intro j
  by_cases ha : before b p j.val < θ
  · obtain ⟨h₁,h₂⟩ := hf j ha
    have hz : v j.val = e + before b p j.val := by simp [v,ha.le]
    have hv' : v (j.val+1) - v j.val ≤ p (b j) := by
      rw [hz]
      simp only [v,step]
      linarith [min_le_right θ (before b p j.val + p (b j))]
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (tangent (hv _) (hv _)) (sub_nonneg.mpr ht'.le)).trans
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv' (hv _).le)
      (sub_nonneg.mpr ht'.le)).trans
    rw [hz, show (1-θ)*(p (b j)/(e + before b p j.val)) =
      p (b j)*((1-θ)/(e + before b p j.val)) by ring]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (sub_nonneg.mpr ht'.le) (hg _) h₂).trans
        (div_le_div_of_nonneg_right h₁ (hg _).le)) (hp _)
  · have ha' := (le_of_not_gt ha).trans (grows b hp (Nat.le_succ _))
    simp only [v,min_eq_left (le_of_not_gt ha), min_eq_left ha',sub_self]
    exact hn _

/-- The exact coefficient in the interpolating bound, in finite form. -/
theorem coefficient {c y h U D : ℝ} (hc : 0 < c) (hy : 0 < y) (hh : 0 < h)
    (hu : 0 < U) (hd : D ≤ 1)
    (hlog : log (c * y * h ^ 2 / U) ≤ log (1 + (1 - D) / (c * h)) + D / (c * h)) :
    2 * c * h ^ 2 / ((1 + (1 - D) / (c * h)) * exp (D / (c * h))) ≤ 2 * U / y := by
  have hb := add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr hd) (mul_pos hc hh).le)
  have hg := exp_le_exp.mpr hlog
  rw [exp_log (by positivity),exp_add,exp_log hb] at hg
  rw [div_le_iff₀ hu] at hg
  rw [div_le_div_iff₀ (by positivity) hy]
  linarith

/-- Strict gain in the leading constant whenever some mass is shared. -/
theorem improvement {D : ℝ} (hd : D < 1) :
    2 * exp (-1) < 2 / ((2 - D) * exp D) := by
  rw [exp_neg,lt_div_iff₀ (mul_pos (by linarith) (exp_pos D)),← div_eq_mul_inv,
    div_mul_eq_mul_div,div_lt_iff₀ (exp_pos 1)]
  have h := add_one_lt_exp (by linarith : 1-D ≠ 0)
  rw [exp_sub,lt_div_iff₀ (exp_pos D)] at h
  linarith

end TopKVoting.SharedRadius
