module

public import Mathlib
/-!
# Randomized two-candidate voting with one intensity threshold

The probability is chosen after observing ballots and before observing distances.
We parameterize the threshold by b = (1 - α)/(1 + α). See notes/random-voting.md.
-/

@[expose] public section
noncomputable section

open Set
namespace RandomVoting

def c (b : ℝ) := (1 - b) / (2 * b)
def d (b : ℝ) := (1 + b) / 2
/-- The original intensity α, also the strong-only lower bound. -/
def strong (b : ℝ) := (1 - b) / (1 + b)
/-- For b > 0 this term comes from a mixed profile. At b = 0 its totalized
value is dominated by the strong-only bound. -/
def mixed (b : ℝ) := 1 / (c b + b / 2 + Real.sqrt 2)
def rate (b : ℝ) := max (max (strong b) b) (mixed b)

variable {b p q t : ℝ} {n m : ℕ}

lemma c_nonneg (hb : b ∈ Ioc (0 : ℝ) 1) : 0 ≤ c b :=
  div_nonneg (sub_nonneg.mpr hb.2) (by have := hb.1; positivity)

lemma dc (hb : b ∈ Ioc (0 : ℝ) 1) : d b + b * c b = 1 := by
  unfold d c
  have := hb.1
  field_simp
  ring

/-- A supporter's guaranteed contribution towards the bound when their
candidate is selected with probability p, comparing against the other one. -/
def credit (b t p : ℝ) (s : Bool) :=
  if s then b * p + d b * t else t / 2

/-- Upper bound on the loss to this supporter if the other candidate
is selected with probability p, comparing against their favorite. -/
def loss (b t p : ℝ) (s : Bool) :=
  if s then p else max 0 (p - c b * t)

lemma credit_nn (hb : b ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hp : 0 ≤ p) (s : Bool) :
    0 ≤ credit b t p s := by
  have := hb.1
  unfold credit d
  split <;> positivity

lemma cross (hb : b ∈ Ioc (0 : ℝ) 1) (ht : rate b ≤ t)
    (hp : 0 ≤ p) (_hq : 0 ≤ q) (hs : p + q = 1) :
    q * max 0 (p - c b * t) ≤ (b * p + d b * t) * (t / 2) := by
  have h0 := hb.1
  have hc := c_nonneg hb
  have ht0 : 0 ≤ t := le_trans h0.le ((le_max_right _ _).trans
    ((le_max_left _ _).trans ht))
  have hm : mixed b ≤ t := (le_max_right _ _).trans ht
  have h := (div_le_iff₀ (by positivity : 0 < c b + b / 2 + Real.sqrt 2)).mp hm
  rcases le_total (p - c b * t) 0 with hl|hl
  · rw [max_eq_left hl, mul_zero]
    unfold d
    positivity
  rw [max_eq_right hl]
  have he : b * p + d b * t = b * (p - c b * t) + t := by
    linarith only [congrArg (· * t) (dc hb)]
  rw [he]
  have hu := mul_le_mul_of_nonneg_right
    (show q - b * t / 2 ≤ Real.sqrt 2 * t - (p - c b * t) by linarith) hl
  nlinarith only [hu, sq_nonneg (p - c b * t - Real.sqrt 2 * t / 2),
    congrArg (· * t ^ 2) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

lemma pair_pos (hb : b ∈ Ioc (0 : ℝ) 1) (ht : rate b ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) (i j : Bool) :
    loss b t q i * loss b t p j ≤ credit b t p i * credit b t q j := by
  have ht' : max (strong b) b ≤ t := (le_max_left _ _).trans ht
  have h0 := hb.1
  have hb' : b ≤ t := (le_max_right _ _).trans ht'
  have ht0 := h0.le.trans hb'
  cases i <;> cases j <;> simp only [loss, credit, Bool.false_eq_true, ↓reduceIte]
  · rcases le_total (q - c b * t) 0 with h|h
    · rw [max_eq_left h, zero_mul]; positivity
    rcases le_total (p - c b * t) 0 with k|k
    · rw [max_eq_left k, mul_zero]; positivity
    rw [max_eq_right h, max_eq_right k]
    have hh : p - c b * t + (q - c b * t) ≤ t := by
      have h1 : 1 = (1 + 2 * c b) * b := by unfold c; field_simp; ring
      have hc := c_nonneg hb
      linarith [mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 1 + 2 * c b)]
    nlinarith [sq_nonneg (p - q)]
  · rw [mul_comm, mul_comm (t / 2)]
    exact cross hb ht hq hp (by linarith)
  · exact cross hb ht hp hq hs
  · have ha : strong b ≤ t := (le_max_left _ _).trans ht'
    have hd : (1 - b) / 2 ≤ d b * t := by
      unfold d
      linarith [(div_le_iff₀ (by positivity : 0 < 1 + b)).mp ha]
    have hb1 := hb.2
    apply le_trans _ (mul_le_mul (add_le_add_right hd (b * p)) (add_le_add_right hd (b * q))
      (by nlinarith) (by unfold d; positivity))
    rw [show q = 1 - p by linarith]
    nlinarith only [mul_nonneg (show 0 ≤ 1 - b ^ 2 by nlinarith) (sq_nonneg (p - 1 / 2))]


lemma pair_bound (hb : b ∈ Icc (0 : ℝ) 1) (ht : rate b ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) (i j : Bool) :
    loss b t q i * loss b t p j ≤ credit b t p i * credit b t q j := by
  rcases hb.1.eq_or_lt with h|h
  · subst b
    have ht' : strong 0 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    norm_num [strong] at ht'
    have hu : q * p ≤ t / 2 * (t / 2) := by nlinarith [sq_nonneg (p-q)]
    cases i <;> cases j <;>
      simpa [loss, credit, c, d, max_eq_right hp, max_eq_right hq, div_eq_mul_inv,
        mul_comm, mul_left_comm, mul_assoc] using hu
  · exact pair_pos ⟨h,hb.2⟩ ht hp hq hs i j

/-- Simultaneously satisfy the two constraints using the same probability. -/
theorem probability (hb : b ∈ Icc (0 : ℝ) 1) (ht : rate b ≤ t)
    (u : Fin n → Bool) (v : Fin m → Bool) :
    ∃ p ∈ Icc (0 : ℝ) 1,
      (∑ j, loss b t p (v j)) ≤ ∑ i, credit b t p (u i) ∧
      (∑ i, loss b t (1-p) (u i)) ≤ ∑ j, credit b t (1-p) (v j) := by
  have ht0 : 0 ≤ t := le_trans hb.1 ((le_max_right _ _).trans
    ((le_max_left _ _).trans ht))
  let f (p : ℝ) := (∑ j, loss b t p (v j)) - ∑ i, credit b t p (u i)
  let g (p : ℝ) := (∑ i, loss b t (1-p) (u i)) - ∑ j, credit b t (1-p) (v j)
  have hz (s : Bool) : loss b t 0 s = 0 := by
    have hc : 0 ≤ c b * t := mul_nonneg (div_nonneg (sub_nonneg.mpr hb.2)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb.1)) ht0
    simp [loss, hc]
  have hf : f 0 ≤ 0 := by
    simp only [f, hz, Finset.sum_const_zero, sub_nonpos]
    exact Finset.sum_nonneg fun _ _ => credit_nn hb ht0 le_rfl _
  have hg : g 1 ≤ 0 := by
    simp only [g, sub_self, hz, Finset.sum_const_zero, sub_nonpos]
    exact Finset.sum_nonneg fun _ _ => credit_nn hb ht0 le_rfl _
  by_cases hg0 : g 0 ≤ 0
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, sub_nonpos.mp hf, sub_nonpos.mp hg0⟩
  by_cases hf1 : f 1 ≤ 0
  · exact ⟨1, right_mem_Icc.mpr zero_le_one, sub_nonpos.mp hf1, sub_nonpos.mp hg⟩
  have hc : Continuous (fun p => f p - g p) := by
    have cl (s : Bool) : Continuous (fun x => loss b t x s) := by
      cases s <;> simp only [loss, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have cr (s : Bool) : Continuous (fun x => credit b t x s) := by
      cases s <;> simp only [credit, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have cf : Continuous f :=
      (continuous_finsetSum _ fun j _ => cl (v j)).sub
        (continuous_finsetSum _ fun i _ => cr (u i))
    have cg : Continuous g :=
      ((continuous_finsetSum _ fun i _ => cl (u i)).sub
        (continuous_finsetSum _ fun j _ => cr (v j))).comp
          (show Continuous (fun p : ℝ => 1 - p) by fun_prop)
    exact cf.sub cg
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0 - g 0) (f 1 - g 1) from ⟨by linarith, by linarith⟩)
  have hq := sub_nonneg.mpr hp.2
  have hprod : (∑ i, loss b t (1-p) (u i)) * (∑ j, loss b t p (v j)) ≤
      (∑ i, credit b t p (u i)) * ∑ j, credit b t (1-p) (v j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      pair_bound hb ht hp.1 hq (by ring) _ _
  change f p - g p = 0 at he
  have h : f p ≤ 0 := by
    by_contra! hn
    have hm : 0 < g p := by linarith
    exact (not_lt.mpr hprod) (by
      rw [mul_comm (∑ i, credit b t p (u i))]
      exact mul_lt_mul_of_nonneg_of_pos (sub_pos.mp hm) (sub_pos.mp hn).le
        (Finset.sum_nonneg fun _ _ => credit_nn hb ht0 hq _)
        (lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => credit_nn hb ht0 hp.1 _)
          (sub_pos.mp hn)))
  exact ⟨p, hp, sub_nonpos.mp h, sub_nonpos.mp (show g p ≤ 0 by linarith)⟩


/-- The two distances of a voter, with the favorite listed first. In line
mode each voter must be between the candidates or beyond the favorite. -/
structure Valid (line : Bool) (b L : ℝ) (s : Bool) (x y : ℝ) : Prop where
  nn : 0 ≤ x
  fav : x ≤ y
  lower : y - x ≤ L
  upper : L ≤ x + y
  intensity : if s then b * (x + y) ≤ y - x else y - x < b * (x + y)
  collinear : line = true → x + y = L ∨ y - x = L

lemma threshold (hb : b ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    b * (x + y) ≤ y - x ↔ x ≤ strong b * y := by
  have := hb.1
  unfold strong
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

variable {x y L : ℝ} {s line : Bool}

lemma Valid.gain (h : Valid line b L s x y) (hb : b ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (hp : 0 ≤ p) :
    credit b t p s * L ≤ p * (y - x) + t * y := by
  have hu := h.upper
  have hi := h.intensity
  cases s <;> simp only [credit, Bool.false_eq_true, ↓reduceIte] at *
  · nlinarith [h.fav]
  · have h0 := hb.1
    have hj : b * L ≤ y - x := le_trans (by gcongr) hi
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hj hp,
      mul_le_mul_of_nonneg_left (show (1 + b) * L ≤ 2 * y by linarith) ht]

lemma Valid.cost (h : Valid line b L s x y) (hb : b ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (hp : 0 ≤ p) :
    p * (y - x) - t * x ≤ loss b t p s * L := by
  have hi := h.intensity
  have hl := h.lower
  have hf := h.fav
  cases s <;> simp only [loss, Bool.false_eq_true, ↓reduceIte] at *
  · have h0 := hb.1
    have h0 : 0 < b := h0.lt_of_ne (by intro he; rw [← he, zero_mul] at hi; linarith)
    have hk : c b * (y - x) ≤ x := by
      unfold c
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    calc
      _ ≤ (p - c b * t) * (y - x) := by nlinarith
      _ ≤ _ := mul_le_mul (le_max_right _ _) hl (by linarith) (le_max_left _ _)
  · nlinarith [h.nn]

/-- n supporters of A and m supporters of B. A true ballot means strong.
The probability of electing A may depend on their reports only. -/
def Guarantee (line : Bool) (b t : ℝ) : Prop :=
  ∀ (n m : ℕ) (u : Fin n → Bool) (v : Fin m → Bool),
  ∃ p ∈ Icc (0 : ℝ) 1,
  ∀ (L : ℝ), 0 ≤ L →
  ∀ (x y : Fin n → ℝ) (z w : Fin m → ℝ),
    (∀ i, Valid line b L (u i) (x i) (y i)) →
    (∀ j, Valid line b L (v j) (z j) (w j)) →
    let A := (∑ i, x i) + ∑ j, w j
    let B := (∑ i, y i) + ∑ j, z j
    p * A + (1-p) * B ≤ (1+t) * min A B

lemma compare_costs (hb : b ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hL : 0 ≤ L) {u : Fin n → Bool} {v : Fin m → Bool}
    {x y : Fin n → ℝ} {z w : Fin m → ℝ}
    (hu : ∀ i, Valid line b L (u i) (x i) (y i))
    (hv : ∀ j, Valid line b L (v j) (z j) (w j))
    (h : (∑ j, loss b t p (v j)) ≤ ∑ i, credit b t p (u i)) :
    p * ((∑ i, x i) + ∑ j, w j) + (1-p) * ((∑ i, y i) + ∑ j, z j) ≤
      (1+t) * ((∑ i, y i) + ∑ j, z j) := by
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hu i).gain hb ht hp
  have hc := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hv j).cost hb ht hp
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at ha hc
  linarith only [ha, hc, mul_le_mul_of_nonneg_right h hL]

theorem upper (line : Bool) (hb : b ∈ Icc (0 : ℝ) 1) (ht : rate b ≤ t) :
    Guarantee line b t := by
  intro n m u v
  obtain ⟨p, hp, ha, hc⟩ := probability hb ht u v
  have ht0 : 0 ≤ t := le_trans hb.1 ((le_max_right _ _).trans
    ((le_max_left _ _).trans ht))
  refine ⟨p, hp, ?_⟩
  intro L hL x y z w hu hv A B
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have hk := compare_costs hb ht0 (sub_nonneg.mpr hp.2) hL hv hu hc
    dsimp [A, B]
    linarith only [hk]
  · exact compare_costs hb ht0 hp.1 hL hu hv ha


/-! ## Lower bounds from two homogeneous groups on a line -/

def Test (line : Bool) (b t p : ℝ) (n m : ℕ) (i j : Bool) : Prop :=
  ∀ x y z w : ℝ, Valid line b 1 i x y → Valid line b 1 j z w →
    p * (m * (w - z) - n * (y - x)) ≤ t * (n * y + m * z)

lemma tests (h : Guarantee line b t) (ht : 0 ≤ t) (n m : ℕ) (i j : Bool) :
    ∃ p : ℝ, Test line b t p n m i j ∧ Test line b t (1-p) m n j i := by
  obtain ⟨p, _, h⟩ := h n m (fun _ => i) (fun _ => j)
  have aux (x y z w : ℝ) (hu : Valid line b 1 i x y) (hv : Valid line b 1 j z w) :=
    h 1 zero_le_one (fun _ => x) (fun _ => y) (fun _ => z) (fun _ => w)
      (fun _ => hu) (fun _ => hv)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_min_of_nonneg _ _ (by positivity : 0 ≤ 1 + t), le_min_iff] at aux
  refine ⟨p, ?_, ?_⟩
  · intro x y z w hu hv
    linarith only [(aux x y z w hu hv).2]
  · intro z w x y hv hu
    linarith only [(aux x y z w hu hv).1]

lemma inside (hb : b ∈ Ioc (0 : ℝ) 1) (i : Bool) :
    Valid line b 1 i (1 - (if i then d b else 1/2)) (if i then d b else 1/2) := by
  obtain ⟨h0,h1⟩ := hb
  cases i <;> constructor <;> simp only [d, Bool.false_eq_true, ↓reduceIte] <;>
    first | linarith | (intro; left; ring)

lemma outside (hb : b ∈ Ioc (0 : ℝ) 1) (j : Bool) {e : ℝ} (he : 0 < e) :
    Valid line b 1 j (if j then 0 else c b + e) ((if j then 0 else c b + e) + 1) := by
  have hc := c_nonneg hb
  have hd := dc hb
  unfold d at hd
  obtain ⟨h0,h1⟩ := hb
  cases j <;> constructor <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | nlinarith | (intro; right; ring)

lemma Test.limit {i j : Bool} (h : Test line b t p n m i j) (hb : b ∈ Ioc (0 : ℝ) 1) :
    p * (m - n * (if i then b else 0)) ≤
      t * (n * (if i then d b else 1/2) + m * (if j then 0 else c b)) := by
  let y := if i then d b else (1:ℝ)/2
  let z (e : ℝ) := if j then 0 else c b + e
  let S := {e : ℝ | p * (m - n * (if i then b else 0)) ≤ t * (n * y + m * z e)}
  have hc : IsClosed S := by
    unfold S z
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      apply isClosed_le <;> fun_prop
  have hs : Ioi (0 : ℝ) ⊆ S := by
    intro e he
    have hk := h _ _ _ _ (inside hb i) (outside hb j he)
    change p * (m * (z e + 1 - z e) - n * (y - (1 - y))) ≤ _ at hk
    rw [show z e + 1 - z e = 1 by ring, mul_one,
      show y - (1 - y) = (if i then b else 0) by
        cases i <;> simp only [y, d, Bool.false_eq_true, ↓reduceIte] <;> ring] at hk
    exact hk
  have mem := closure_minimal hs hc
  rw [closure_Ioi] at mem
  simpa only [S, mem_ofPred, z, add_zero, y] using mem (show (0 : ℝ) ∈ Ici 0 from le_rfl)

theorem same_lower (hb : b ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (h : Guarantee line b t) :
    max (strong b) b ≤ t := by
  have h0 := hb.1
  apply max_le
  · obtain ⟨p, h₁, h₂⟩ := tests h ht 1 1 true true
    have ha := h₁.limit hb
    have hk := h₂.limit hb
    simp only [↓reduceIte, Nat.cast_one, d] at ha hk
    unfold strong
    rw [div_le_iff₀ (by positivity)]
    linarith
  · obtain ⟨p, h₁, h₂⟩ := tests h ht 1 1 false false
    have ha := h₁.limit hb
    have hk := h₂.limit hb
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at ha hk
    have hd := dc hb
    unfold d at hd
    linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hk) h0.le,
      congrArg (· * t) hd]


/-- For every real r > b, approximate r by ratios of group sizes. The
probabilities may change with those sizes, so eliminate them first. -/
lemma ratio_lower (hb : b ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (h : Guarantee line b t)
    (r : ℝ) (hr : b < r) :
    r - b ≤ t * (d b + r * c b) + t * r / 2 * (r - b) := by
  suffices ∀ a : ℝ, a ≤ b ∨ a - b ≤ t * (d b + a * c b) + t * a / 2 * (a - b) from
    (this r).resolve_left hr.not_ge
  intro a
  refine Rat.denseRange_cast.induction_on (p := fun x : ℝ =>
    x ≤ b ∨ x - b ≤ t * (d b + x * c b) + t * x / 2 * (x - b)) a ?_ ?_
  · change IsClosed (Iic b ∪ {x : ℝ | x - b ≤ t * (d b + x * c b) + t * x / 2 * (x - b)})
    apply isClosed_Iic.union
    apply isClosed_le <;> fun_prop
  intro q
  by_cases hq : (q : ℝ) ≤ b
  · exact Or.inl hq
  right
  have hp : (0 : ℝ) < q := hb.1.trans (not_le.mp hq)
  have hq' : (0 : ℚ) < q := by exact_mod_cast hp
  obtain ⟨p, ha, hk⟩ := tests h ht q.den q.num.toNat true false
  have hx := ha.limit hb
  have hy := hk.limit hb
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (q.num.toNat : ℝ) = q * (q.den : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hn.ne', ← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq'.le)]
  simp only [Bool.false_eq_true, ↓reduceIte, he] at hx hy
  have hi : p * ((q : ℝ) - b) ≤ t * (d b + q * c b) :=
    (mul_le_mul_iff_left₀ hn).mp (by linarith only [hx])
  have hj : 1 - p ≤ t * q / 2 :=
    (mul_le_mul_iff_left₀ hn).mp (by linarith only [hy])
  linarith only [hi, mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr (not_le.mp hq).le)]

theorem mixed_lower (hb : b ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (h : Guarantee line b t) :
    mixed b ≤ t := by
  have h0 := hb.1
  have hc := c_nonneg hb
  have hs : 0 < Real.sqrt 2 := by positivity
  have ha := ratio_lower hb ht h (b + Real.sqrt 2) (by linarith)
  unfold mixed
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hs).mp
  linarith only [ha, congrArg (· * t) (dc hb),
    congrArg (· * t) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

/-- Exact excess over 1, for arbitrary metric data and already on the line.
No restriction to rational probabilities or bounded electorates. -/
theorem sharp_pos (line : Bool) (hb : b ∈ Ioc (0 : ℝ) 1) :
    IsLeast {t : ℝ | 0 ≤ t ∧ Guarantee line b t} (rate b) := by
  refine ⟨⟨hb.1.le.trans ?_, upper line ⟨hb.1.le,hb.2⟩ le_rfl⟩, ?_⟩
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · intro t ht
    exact max_le (same_lower hb ht.1 ht.2) (mixed_lower hb ht.1 ht.2)




/-- Including both endpoint intensities. At b = 0 every valid ballot is strong. -/
theorem sharp (line : Bool) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsLeast {t : ℝ | 0 ≤ t ∧ Guarantee line b t} (rate b) := by
  rcases hb.1.eq_or_lt with h|h
  · subst b
    refine ⟨⟨hb.1.trans ((le_max_right _ _).trans (le_max_left _ _)), upper line hb le_rfl⟩, ?_⟩
    intro t ht
    obtain ⟨p, ha, hk⟩ := tests ht.2 ht.1 1 1 true true
    have hu : Valid line 0 1 true (1/2) (1/2) := by constructor <;> norm_num
    have hv : Valid line 0 1 true 0 1 := by constructor <;> norm_num
    have h₁ := ha _ _ _ _ hu hv
    have h₂ := hk _ _ _ _ hu hv
    norm_num at h₁ h₂
    have hs : 1 ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hm : mixed 0 ≤ 1 := by
      norm_num [mixed, c]
      rw [← one_div, div_le_iff₀ (by positivity)]
      linarith
    unfold rate
    apply max_le _ (hm.trans (by linarith))
    norm_num [strong]
    linarith
  · exact sharp_pos line ⟨h,hb.2⟩

/-- With the favorite at 0 and its rival at L, every admissible pair of
line distances is realized by an actual coordinate. Reflect for B voters. -/
theorem Valid.coordinate (h : Valid true b L s x y) :
    ∃ z : ℝ, |z| = x ∧ |z - L| = y := by
  have hy := h.nn.trans h.fav
  rcases h.collinear rfl with he|he
  · exact ⟨x, abs_of_nonneg h.nn, by rw [show x - L = -y by linarith, abs_neg,
      abs_of_nonneg hy]⟩
  · exact ⟨-x, by rw [abs_neg, abs_of_nonneg h.nn],
      by rw [show -x - L = -y by linarith, abs_neg, abs_of_nonneg hy]⟩

/-! ## Unique optimal threshold -/

theorem strong_anti : StrictAntiOn strong (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h0 := hx.1
  have h1 := hy.1
  unfold strong
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem mixed_mono : StrictMonoOn mixed (Ioc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h0 := hx.1
  have h1 := hy.1
  have hc := c_nonneg hy
  have hd := c_nonneg hx
  unfold mixed
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : c y + y / 2 < c x + x / 2 := by
    unfold c
    have hlt := mul_pos (sub_pos.mpr hxy)
      (show 0 < 1 - x * y by nlinarith [hy.2])
    field_simp
    linarith
  linarith

lemma crossing :
    ∃ x ∈ Icc (0.40377208 : ℝ) 0.40377209, strong x = mixed x := by
  let f (x : ℝ) := (1 - x) * (1 - x + x^2 + 2*x*Real.sqrt 2) - 2*x*(1+x)
  have hc : Continuous f := by unfold f; fun_prop
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg 2
  have hl : 1.414213562 < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < 1.414213563 := by nlinarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc'
    (by norm_num : (0.40377208 : ℝ) ≤ 0.40377209) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0.40377209) (f 0.40377208) by
      unfold f
      constructor <;> linarith)
  refine ⟨x, hx, ?_⟩
  have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 := hi.1
  have h := c_nonneg ⟨hi.1,hi.2.le⟩
  unfold strong mixed
  rw [div_eq_div_iff (by positivity) (by positivity)]
  unfold c
  unfold f at he
  field_simp
  linarith

/-- The optimal excess equals the optimal ballot threshold α. -/
theorem optimal :
    ∃ x ∈ Ioo (0 : ℝ) 1, strong x = mixed x ∧ rate x = strong x ∧
      rate x ∈ Ioo (0.42473269 : ℝ) 0.42473272 ∧
      ∀ y ∈ Icc (0 : ℝ) 1, y ≠ x → rate x < rate y := by
  obtain ⟨x, hx, he⟩ := crossing
  have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 := hi.1
  have hα : strong x ∈ Ioo (0.42473269 : ℝ) 0.42473272 := by
    unfold strong
    rw [mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith [hx.1,hx.2]
  have hr : rate x = strong x := by
    unfold rate
    rw [← he, max_eq_left (show x ≤ strong x by linarith [hx.2,hα.1]), max_self]
  refine ⟨x, hi, he, hr, hr.symm ▸ hα, ?_⟩
  intro y hy hne
  rw [hr]
  rcases lt_or_gt_of_ne hne with h|h
  · exact (strong_anti hy ⟨hi.1.le,hi.2.le⟩ h).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  · rw [he]
    exact (mixed_mono ⟨hi.1,hi.2.le⟩ ⟨hi.1.trans h,hy.2⟩ h).trans_le (le_max_right _ _)

end RandomVoting
