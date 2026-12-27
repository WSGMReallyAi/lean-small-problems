module

public import LeanSmallProblems.TopKVoting.LogBudget

/-! # A uniform strict improvement over three for every positive reporting fraction -/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.RandomUpper
open Paper Biased Ballots Mixed TwoOmissions LogBudget
open Cycles (avg_mul avg_add avg_sub avg_const)

variable {k n : ℕ}

/-- A supporting line for the initial cost of a row. -/
lemma start {u M B : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hm : 0 < M) (hb : 0 < B)
    (h : (1 - u) * M < B) :
    -log u - ((1 - u)/(u*M)) * (B-M) ≤ -log (1-(1 - u) * M/B) := by
  have hpos : 0 < 1-(1 - u) * M/B := sub_pos.mpr ((div_lt_one hb).mpr h)
  have hs : 1-(1 - u) * M/B - u ≤ (1 - u)/M * (B-M) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (sq_nonneg (B-M))]
  have ht := (tangent hu hpos).trans (div_le_div_of_nonneg_right hs hu.le)
  rw [show ((1 - u)/M*(B-M))/u = (1 - u)/(u*M)*(B-M) by ring] at ht
  linarith

lemma combine (σ : Profile k n) (hk : 1 ≤ k) (d : Fin n)
    (X p : Fin n → ℝ) (Z : σ.voters → Fin n → ℝ) (B : σ.voters → ℝ)
    {u t c : ℝ} (hu : 0 < u) (hu' : u < 1) (hl : 1 ≤ -log u)
    (ht : 0 < t) (hc : 0 ≤ c) (htc : -log t ≤ 1 + c)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (hx : ∀ a, 1 ≤ X a) (hd : X d = 1)
    (hz : ∀ i a, Z i a ≤ X a) (hi : ∀ i a, X a - Z i a ≤ B i)
    (hpre : ∀ i (j : Fin k), ¬Slots.early (σ.report i) j d →
      Z i (σ.report i j) ≤ before (σ.report i) (weight p d) j.val)
    (hgain : ∀ a, (1 - u) * share σ B < share σ (fun i => Z i a)) :
    (1 - u) * (-log u) < 1 + c + (n : ℝ) * (t / k) := by
  let M := share σ B
  let g := (1 - u) * M
  have hb (i) : 1 ≤ B i := by
    let j : Fin k := ⟨0,hk⟩
    have he := hpre i j (by rintro ⟨l,hl',_⟩; exact (Nat.not_lt_zero l.val hl'))
    simp only [j,before,range_zero,sum_empty] at he
    linarith [hi i (σ.report i j),hx (σ.report i j)]
  have hm : 1 ≤ M := (avg_const (σ := σ) 1).symm.le.trans (mono σ hb)
  have hm' : 0 < M := by linarith
  have hg : 0 ≤ g := mul_nonneg (by linarith) hm'.le
  have hg' : g < 1 := (hgain d).trans_le ((mono σ fun i => hz i d).trans
    ((avg_const (σ := σ) (X d)).le.trans hd.le))
  have hu'' : 1-g ≤ u := by unfold g; nlinarith
  let r (i) (a) := (X a-Z i a)/(X a-g)
  let w (a) := price p d u a + t/k
  have hw (a) : 0 < w a := add_pos_of_nonneg_of_pos (price_nonneg hp hu hl d a)
    (div_pos ht (by exact_mod_cast hk))
  have hr (a) : share σ (fun i => r i a) < 1 := by
    have hh : share σ (fun i => r i a) = share σ (fun i => X a-Z i a)/(X a-g) := by
      unfold r share
      rw [← sum_div,div_right_comm]
    rw [hh,avg_sub,avg_const,div_lt_iff₀ (by linarith [hx a] : 0 < X a-g),one_mul]
    exact sub_lt_sub_left (hgain a) _
  have hrow (i) : -log u - ((1 - u)/(u*M)) * (B i-M) ≤ c + ∑ a, w a * r i a :=
    (start hu hu'.le hm' (by linarith [hb i]) (hg'.trans_le (hb i))).trans
    (row (σ.report i) hk d X (Z i) p u t c (B i) g hu hl ht hc htc
      (hb i) hg hg' hu'' hp hx hd (hz i) (hi i) (hpre i))
  have hv := mono σ hrow
  have hsum : share σ (fun i => ∑ a, w a * r i a) =
      ∑ a, w a * share σ (fun i => r i a) := by
    unfold share
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun a _ => by rw [← mul_sum,mul_div_assoc]
  rw [avg_sub,avg_const,avg_mul,avg_sub,avg_const,show share σ B = M from rfl,
    sub_self,mul_zero,sub_zero,avg_add,avg_const,hsum] at hv
  have hs' : ∑ a, w a * share σ (fun i => r i a) < ∑ a, w a := by
    have hh (a) : w a * share σ (fun i => r i a) < w a :=
      mul_lt_of_lt_one_right (hw a) (hr a)
    exact sum_lt_sum (fun a _ => (hh a).le) ⟨d,mem_univ _,hh d⟩
  have hw' : ∑ a, w a = 1 + u * (-log u) + (n : ℝ) * (t / k) := by
    simp [w,price,sum_add_distrib,hs]
  linarith

variable [NeZero n]

def origin (x : Attack n) := x.property.2.choose

def mass (s : Finset (Attack n)) (z : Attack n → ℝ) (d a : Fin n) :=
  ∑ x ∈ s, if origin x = a then z x * x.val d else 0

omit [NeZero n] in
lemma mass_sum (s : Finset (Attack n)) (z : Attack n → ℝ) (d : Fin n) :
    ∑ a, mass s z d a = ∑ x ∈ s, z x * x.val d := by
  unfold mass
  rw [sum_comm]
  simp

omit [NeZero n] in
lemma prefix_le (b : Report k n) (d : Fin n) (s : Finset (Attack n)) (z : Attack n → ℝ)
    (hz : ∀ x ∈ s, 0 ≤ z x) (j : Fin k) (he : ¬Slots.early b j d) :
    ∑ x ∈ s, z x * suffix b x.val (b j) ≤ before b (weight (mass s z d) d) j.val := by
  let P (x : Attack n) (a) := if origin x = a then z x * x.val d else 0
  have hp (x) (hx : x ∈ s) (a) : 0 ≤ P x a := by
    unfold P
    split
    · exact mul_nonneg (hz x hx) (x.property.1 d)
    · exact le_rfl
  have ha (x) (hx : x ∈ s) : z x * suffix b x.val (b j) ≤ before b (P x) j.val := by
    by_cases h : Slots.early b j (origin x)
    · have ht := prior b (hp x hx) h
      rw [show P x (origin x) = z x * x.val d by simp [P]] at ht
      exact (mul_le_mul_of_nonneg_left (suffix_le (Slots.tail b j d he)) (hz x hx)).trans ht
    · have ht := grows b (hp x hx) (Nat.zero_le j.val)
      have hn : 0 ≤ before b (P x) j.val := by simpa [before] using ht
      have ho : x.val (origin x) = 0 := x.property.2.choose_spec
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hz x hx)
        ((suffix_le (Slots.tail b j (origin x) h)).trans ho.le)) hn
  apply (sum_le_sum ha).trans
  unfold before
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  have hi' := (mem_range.mp hi).trans j.isLt
  simp only [dite_eq_left hi',weight,mass,P]
  apply le_add_of_nonneg_right
  split <;> norm_num

/-- A failed lottery bound yields attacks with minimum column sum one.
All columns have strictly positive gain against the very same mixture. -/
lemma normalized (σ : Profile k n) {u : ℝ} (hd : 1 ≤ 3 - 2 * u)
    (bad : ¬solves σ.report (fun _ => 1) (3-2*u)) :
    ∃ (s : Finset (Attack n)) (z : Attack n → ℝ) (d : Fin n),
      (∀ x ∈ s, 0 ≤ z x) ∧ (∀ a, 1 ≤ ∑ x ∈ s, z x * x.val a) ∧
      (∑ x ∈ s, z x * x.val d) = 1 ∧
      ∀ a, (1-u) * share σ (fun i => ∑ x ∈ s, z x * inversion (σ.report i) x.val) <
        share σ (fun i => ∑ x ∈ s, z x * suffix (σ.report i) x.val a) := by
  obtain ⟨s,_,z₀,hz₀,hg⟩ := (failure _ _ (fun _ => zero_le_one) hd).mp bad
  let X₀ (a) := ∑ x ∈ s, z₀ x * x.val a
  have hh (a) : 0 < X₀ a := by
    by_contra! he
    apply (hg a).not_ge
    apply sum_nonpos
    intro i _
    rw [one_mul]
    apply le_trans _ he
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hz₀ x hx)
    exact (sub_le_self _ (mul_nonneg (by linarith : 0 ≤ (3-2*u-1)/2)
      (le_max_left _ _))).trans (suffix_le (Or.inl rfl))
  obtain ⟨d,_,hmin⟩ := exists_min_image univ X₀ univ_nonempty
  let z x := z₀ x / X₀ d
  have hz (x) (hx : x ∈ s) := div_nonneg (hz₀ x hx) (hh d).le
  let X (a) := ∑ x ∈ s, z x * x.val a
  let Z (i) (a) := ∑ x ∈ s, z x * suffix (σ.report i) x.val a
  let B (i) := ∑ x ∈ s, z x * inversion (σ.report i) x.val
  have he (a) : X a = X₀ a / X₀ d := by
    simp only [X,z,div_mul_eq_mul_div,← sum_div]
    rfl
  have hX (a) : 1 ≤ X a := by
    rw [he,le_div_iff₀ (hh d),one_mul]
    exact hmin a (mem_univ _)
  have hXd : X d = 1 := by rw [he,div_self (hh d).ne']
  refine ⟨s,z,d,hz,hX,hXd,?_⟩
  intro a
  have eq (i) : Z i a - (1 - u)*B i = (1 * blend (3-2*u) s z₀ (σ.report i) a) / X₀ d := by
    unfold blend test Z B z
    rw [one_mul,mul_sum,← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun x _ => by ring
  have ht' : 0 < share σ (fun i => Z i a - (1 - u)*B i) := by
    unfold share
    simp only [eq,← sum_div]
    exact div_pos (div_pos (hg a) (hh d)) (by positivity)
  rw [avg_sub,avg_mul] at ht'
  exact sub_pos.mp ht'

/-- A dimension-free sufficient condition. The parameters t,c are free. -/
theorem upper (hk : 1 ≤ k) (hkn : k ≤ n) {u t c : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hl : 1 ≤ -log u)
    (ht : 0 < t) (hc : 0 ≤ c) (htc : -log t ≤ 1 + c)
    (h : 1 + c + (n : ℝ) * (t / k) ≤ (1 - u) * (-log u)) :
    optimal k n ≤ 3 - 2 * u := by
  have hd : 1 ≤ 3-2*u := by linarith
  apply (attained hk hkn).2
  refine ⟨hd,?_⟩
  intro σ
  by_contra bad
  obtain ⟨s,z,d,hz,hX,hXd,hgain⟩ := normalized σ hd bad
  let X (a) := ∑ x ∈ s, z x * x.val a
  let Z (i) (a) := ∑ x ∈ s, z x * suffix (σ.report i) x.val a
  let B (i) := ∑ x ∈ s, z x * inversion (σ.report i) x.val
  have hp (a) : 0 ≤ mass s z d a := by
    apply sum_nonneg
    intro x hx
    split
    · exact mul_nonneg (hz x hx) (x.property.1 d)
    · exact le_rfl
  apply h.not_gt
  apply combine σ hk d X (mass s z d) Z B hu hu' hl ht hc htc hp
    ((mass_sum s z d).trans hXd) hX hXd
  · exact fun i a => sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (suffix_le (Or.inl rfl)) (hz x hx)
  · intro i a
    unfold X Z B
    rw [← sum_sub_distrib]
    exact sum_le_sum fun x hx => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (suffix_gap _) (hz x hx)
  · exact fun i j => prefix_le (σ.report i) d s z hz j
  · exact hgain

end TopKVoting.RandomUpper
