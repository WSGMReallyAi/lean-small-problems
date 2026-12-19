module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Two CHSH scores with bounded signalling to a joint marginal

See Toner, quant-ph/0601172, §4 for the no-signalling case.
We work with conditional probabilities, without a quantum-realizability assumption.
Each Boolean output encodes a sign, with false representing +1.
-/

@[expose] public section
noncomputable section
namespace CHSH

/-- Sum over one binary output. -/
def both (f : Bool → ℝ) := f false + f true

abbrev PairLaw := Bool → Bool → ℝ
abbrev Law := Bool → Bool → Bool → ℝ
/-- Inputs x, y, z followed by the three output bits a, b, c. -/
abbrev Box := Bool → Bool → Bool → Law

def ab (p : Law) : PairLaw := fun a b => both (p a b)
def ac (p : Law) : PairLaw := fun a c => both fun b => p a b c
def bc (p : Law) : PairLaw := fun b c => both fun a => p a b c

def mass (p : Law) := both fun a => both (ab p a)
def corr (q : PairLaw) := q false false - q false true - q true false + q true true
/-- Total variation distance on a finite pair of bits. -/
def tv (p q : PairLaw) := (both fun b => both fun c => |p b c - q b c|) / 2

structure Valid (p : Box) (d : PairLaw) : Prop where
  nonneg : ∀ x y z a b c, 0 ≤ p x y z a b c
  norm : ∀ x y z, mass (p x y z) = 1
  ab_eq : ∀ x y z, ab (p x y z) = ab (p x y false)
  ac_eq : ∀ x y z, ac (p x y z) = ac (p x false z)
  budget : ∀ y z, tv (bc (p false y z)) (bc (p true y z)) ≤ d y z

def sign (a : Bool) : ℝ := if a then -1 else 1

/-- Half the contribution of one setting of Bob to the AB score. -/
def bob (p : Box) (y : Bool) :=
  (corr (ab (p false y false)) + sign y * corr (ab (p true y false))) / 2

def charlie (p : Box) (z : Bool) :=
  (corr (ac (p false false z)) + sign z * corr (ac (p true false z))) / 2

def scoreAB (p : Box) := 2 * both (bob p)
def scoreAC (p : Box) := 2 * both (charlie p)

lemma corr_diff (p q : PairLaw) : |corr p - corr q| ≤ 2 * tv p q := by
  unfold corr tv both
  rw [abs_le]
  constructor <;> linarith [le_abs_self (p false false - q false false),
    neg_le_abs (p false false - q false false), le_abs_self (p true true - q true true),
    neg_le_abs (p true true - q true true), le_abs_self (p false true - q false true),
    neg_le_abs (p false true - q false true), le_abs_self (p true false - q true false),
    neg_le_abs (p true false - q true false)]

/-- Two triangle inequalities for correlations from the same joint law. -/
lemma triangle {p : Law} (hn : ∀ a b c, 0 ≤ p a b c) (hm : mass p = 1) :
    |corr (ab p) + corr (ac p)| ≤ 1 + corr (bc p) ∧
    |corr (ab p) - corr (ac p)| ≤ 1 - corr (bc p) := by
  rw [← hm, abs_le, abs_le]
  unfold mass corr ab ac bc both
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [hn false false false, hn true true true]
  · linarith [hn false true true, hn true false false]
  · linarith [hn false false true, hn true true false]
  · linarith [hn false true false, hn true false true]

lemma unit_of_triangle {a b c : ℝ} (h : |a + b| ≤ 1 + c ∧ |a - b| ≤ 1 - c) :
    |a| ≤ 1 ∧ |b| ≤ 1 := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := And.intro (abs_le.mp h.1) (abs_le.mp h.2)
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

lemma sign_abs (y : Bool) : |sign y| = 1 := by simp [sign, apply_ite abs]

lemma sign_flip (y : Bool) : sign (!y) = -sign y := by cases y <;> norm_num [sign]

lemma avg_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (y : Bool) :
    |(a + sign y * b) / 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht := abs_add_le a (sign y * b)
  rw [abs_mul, sign_abs] at ht
  linarith

variable {p : Box} {d : PairLaw}

lemma Valid.unit (h : Valid p d) (i : Bool) :
    |bob p i| ≤ 1 ∧ |charlie p i| ≤ 1 := by
  have aux := fun x y z => unit_of_triangle (triangle (h.nonneg x y z) (h.norm x y z))
  exact ⟨avg_le (aux false i false).1 (aux true i false).1 i,
    avg_le (aux false false i).2 (aux true false i).2 i⟩

lemma abs_sum_iff (a b r : ℝ) :
    |a| + |b| ≤ r ↔ |a + b| ≤ r ∧ |a - b| ≤ r := by
  constructor
  · intro h
    exact ⟨(abs_add_le a b).trans h, (abs_sub a b).trans h⟩
  · rintro ⟨h, k⟩
    rw [abs_le] at h k
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp (disch := assumption) only [abs_of_nonneg, abs_of_nonpos] <;> linarith

lemma combine {a b u v w : ℝ} (ha : |a| ≤ 1 + u) (hb : |b| ≤ 1 - v)
    (hw : |u - v| ≤ 2 * w) (y : Bool) : |(a + sign y * b) / 2| ≤ 1 + w := by
  have ht := abs_add_le a (sign y * b)
  rw [abs_mul, sign_abs] at ht
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [(abs_le.mp hw).2]

/-- A crossed pair of settings consumes only its own budget. -/
lemma Valid.cross (h : Valid p d) (y : Bool) :
    |bob p y| + |charlie p (!y)| ≤ 1 + d y (!y) := by
  have t := fun x => triangle (h.nonneg x y (!y)) (h.norm x y (!y))
  have v := (corr_diff _ _).trans (mul_le_mul_of_nonneg_left (h.budget y (!y)) zero_le_two)
  rw [abs_sum_iff]
  unfold bob charlie
  rw [← h.ab_eq false y (!y), ← h.ab_eq true y (!y), ← h.ac_eq false y (!y),
    ← h.ac_eq true y (!y), sign_flip]
  constructor
  · convert combine (t false).1 (t true).2 v y using 2
    ring
  · have v' : |-corr (bc (p false y (!y))) - -corr (bc (p true y (!y)))| ≤
        2 * d y (!y) := by rw [neg_sub_neg, abs_sub_comm]; exact v
    have ha := (t false).2
    have hb := (t true).1
    have h₁ : |corr (ab (p false y (!y))) - corr (ac (p false y (!y)))| ≤
        1 + -corr (bc (p false y (!y))) := by simpa [sub_eq_add_neg] using ha
    have h₂ : |corr (ab (p true y (!y))) + corr (ac (p true y (!y)))| ≤
        1 - -corr (bc (p true y (!y))) := by simpa using hb
    convert combine h₁ h₂ v' y using 2
    ring

theorem Valid.bounds (h : Valid p d) :
    |scoreAB p| ≤ 4 ∧ |scoreAC p| ≤ 4 ∧
    |scoreAB p| + |scoreAC p| ≤ 4 + 2 * (d false true + d true false) := by
  unfold scoreAB scoreAC both
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha := abs_add_le (bob p false) (bob p true)
  have hb := abs_add_le (charlie p false) (charlie p true)
  refine ⟨?_, ?_, ?_⟩
  · linarith [(h.unit false).1, (h.unit true).1]
  · linarith [(h.unit false).2, (h.unit true).2]
  · have hf := h.cross false
    have ht := h.cross true
    simp only [Bool.not_false, Bool.not_true] at hf ht
    linarith


/-! ## Realizing prescribed setting contributions -/

/-- The CHSH coefficient at an input pair. -/
def phase (x y : Bool) : ℝ := if x then sign y else 1

/-- Choose the least feasible correlation subject to the lower bound -r. -/
def link (u v r : ℝ) : ℝ := max (|u + v| - 1) (-r)

lemma link_spec {u v r : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hr : 0 ≤ r)
    (hs : |u| + |v| ≤ 1 + r) :
    |link u v r| ≤ r ∧ |u + v| ≤ 1 + link u v r ∧ |u - v| ≤ 1 - link u v r := by
  have hp := (abs_sum_iff _ _ _).mp hs
  have hd : |u + v| + |u - v| ≤ 2 := by
    rw [abs_sum_iff, abs_le, abs_le]
    rw [abs_le] at hu hv
    constructor <;> constructor <;> linarith
  unfold link
  rw [abs_le]
  refine ⟨⟨le_max_right _ _, max_le (by linarith [hp.1]) (by linarith)⟩, ?_, ?_⟩
  · linarith [le_max_left (|u + v| - 1) (-r)]
  · have he : max (|u + v| - 1) (-r) ≤ 1 - |u - v| :=
      max_le (by linarith) (by linarith [hp.2])
    linarith

lemma weight_nonneg {u v k m n : ℝ} (hm : |m| = 1) (hn : |n| = 1)
    (ha : |u + v| ≤ 1 + k) (hb : |u - v| ≤ 1 - k) :
    0 ≤ 1 + m * u + n * v + m * n * k := by
  have ht : m = n ∨ m = -n := abs_eq_abs.mp (hm.trans hn.symm)
  have hn2 : n * n = 1 := by
    rw [← sq, ← sq_abs, hn, one_pow]
  rcases ht with rfl | h
  · have hl := neg_le_abs (m * (u + v))
    rw [abs_mul, hm] at hl
    rw [hn2]
    linarith
  · have hl := neg_le_abs (-n * (u - v))
    rw [abs_mul, abs_neg, hn] at hl
    rw [h, neg_mul n n, hn2]
    linarith

/-- A law with unbiased singles and specified pair correlations. -/
def joint (u v w : ℝ) : Law := fun a b c =>
  (1 + sign a * sign b * u + sign a * sign c * v + sign b * sign c * w) / 8

def marginal (u : ℝ) : PairLaw := fun a b => (1 + sign a * sign b * u) / 4

lemma joint_ab (u v w : ℝ) : ab (joint u v w) = marginal u := by
  funext a b
  simp only [ab, both, joint, marginal, show sign false = 1 from rfl, show sign true = -1 from rfl]
  ring

lemma joint_ac (u v w : ℝ) : ac (joint u v w) = marginal v := by
  funext a c
  simp only [ac, both, joint, marginal, show sign false = 1 from rfl, show sign true = -1 from rfl]
  ring

lemma joint_bc (u v w : ℝ) : bc (joint u v w) = marginal w := by
  funext b c
  simp only [bc, both, joint, marginal, show sign false = 1 from rfl, show sign true = -1 from rfl]
  ring

lemma joint_mass (u v w : ℝ) : mass (joint u v w) = 1 := by
  rw [mass, joint_ab]
  norm_num [both, marginal, sign]
  ring

lemma marginal_corr (u : ℝ) : corr (marginal u) = u := by
  norm_num [corr, marginal, sign]
  ring

lemma marginal_tv (u v : ℝ) : tv (marginal u) (marginal v) = |u - v| / 2 := by
  have e (a b : Bool) : |marginal u a b - marginal v a b| = |u - v| / 4 := by
    unfold marginal
    rw [show (1 + sign a * sign b * u) / 4 - (1 + sign a * sign b * v) / 4 =
      sign a * sign b * (u-v) / 4 by ring, abs_div, abs_mul, abs_mul, sign_abs, sign_abs]
    norm_num
  simp only [tv, both, e]
  ring

lemma phase_abs (x y : Bool) : |phase x y| = 1 := by simp [phase, apply_ite abs, sign_abs]

lemma sign_sq (a : Bool) : sign a * sign a = 1 := by
  rw [← sq, ← sq_abs, sign_abs, one_pow]

def model (u v : Bool → ℝ) (k : PairLaw) : Box := fun x y z =>
  joint (phase x y * u y) (phase x z * v z) (phase x y * phase x z * k y z)

lemma model_bob (u v : Bool → ℝ) (k : PairLaw) : bob (model u v k) = u := by
  funext y
  simp only [bob, model, joint_ab, marginal_corr, phase, Bool.false_eq_true, ↓reduceIte]
  rw [← mul_assoc, sign_sq]
  ring

lemma model_charlie (u v : Bool → ℝ) (k : PairLaw) : charlie (model u v k) = v := by
  funext z
  simp only [charlie, model, joint_ac, marginal_corr, phase, Bool.false_eq_true, ↓reduceIte]
  rw [← mul_assoc, sign_sq]
  ring


/-- Minimum TV required for two given signed contributions. -/
def demand (u v : ℝ) := max 0 (|u| + |v| - 1)

def coupling (u v : Bool → ℝ) : PairLaw :=
  fun y z => link (u y) (v z) (demand (u y) (v z))

lemma model_nonneg {u v k : ℝ} (hu : |u + v| ≤ 1 + k) (hv : |u - v| ≤ 1 - k)
    (x y z a b c : Bool) :
    0 ≤ joint (phase x y * u) (phase x z * v) (phase x y * phase x z * k) a b c := by
  have h (i j : Bool) : |sign a * sign i * phase x j| = 1 := by
    rw [abs_mul, abs_mul, sign_abs, sign_abs, phase_abs, one_mul, one_mul]
  have e := weight_nonneg (h b y) (h c z) hu hv
  rw [show sign a * sign b * phase x y * (sign a * sign c * phase x z) =
      sign a * sign a * (sign b * sign c * (phase x y * phase x z)) by ring, sign_sq] at e
  unfold joint
  exact div_nonneg (by convert e using 1; ring) (by norm_num)

lemma tv_nonneg (q r : PairLaw) : 0 ≤ tv q r := by
  unfold tv both
  exact div_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))) zero_le_two

lemma model_valid {u v : Bool → ℝ} (hd : ∀ y z, 0 ≤ d y z)
    (hu : ∀ y, |u y| ≤ 1) (hv : ∀ z, |v z| ≤ 1)
    (hc : ∀ y, |u y| + |v (!y)| ≤ 1 + d y (!y)) :
    Valid (model u v (coupling u v)) d := by
  have hk (y z : Bool) := link_spec (hu y) (hv z)
    (show 0 ≤ demand (u y) (v z) from le_max_left _ _)
    (by unfold demand; linarith [le_max_right (0 : ℝ) (|u y| + |v z| - 1)])
  refine ⟨fun x y z => model_nonneg (hk y z).2.1 (hk y z).2.2 x y z,
    fun _ _ _ => joint_mass _ _ _, ?_, ?_, ?_⟩
  · intros
    simp only [model, joint_ab]
  · intros
    simp only [model, joint_ac]
  · intro y z
    simp only [model, joint_bc, marginal_tv, phase, Bool.false_eq_true, ↓reduceIte, one_mul]
    by_cases h : z = y
    · subst z
      simpa [sign_sq] using hd y y
    · have hz : z = !y := by simp [Bool.eq_not_iff, h]
      subst z
      rw [sign_flip, mul_neg, sign_sq, neg_one_mul, sub_neg_eq_add, ← two_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb : demand (u y) (v (!y)) ≤ d y (!y) :=
        max_le (hd _ _) (by linarith [hc y])
      have he : |coupling u v y (!y)| ≤ d y (!y) := (hk y (!y)).1.trans hb
      linarith

/-- Exact region before projecting to the two scores. -/
theorem settings_iff (hd : ∀ y z, 0 ≤ d y z) (u v : Bool → ℝ) :
    (∃ p, Valid p d ∧ bob p = u ∧ charlie p = v) ↔
    (∀ y, |u y| ≤ 1) ∧ (∀ z, |v z| ≤ 1) ∧
      ∀ y, |u y| + |v (!y)| ≤ 1 + d y (!y) := by
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨fun y => (hp.unit y).1, fun z => (hp.unit z).2, hp.cross⟩
  · rintro ⟨hu, hv, hc⟩
    exact ⟨_, model_valid hd hu hv hc, model_bob .., model_charlie ..⟩


/-- The same model minimizes every entry of the TV budget at once. -/
def leastBudget (u v : Bool → ℝ) : PairLaw :=
  fun y z => if y = z then 0 else demand (u y) (v z)

lemma leastBudget_nonneg (u v : Bool → ℝ) (y z : Bool) : 0 ≤ leastBudget u v y z := by
  unfold leastBudget
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem leastBudget_iff (u v : Bool → ℝ) (hu : ∀ y, |u y| ≤ 1) (hv : ∀ z, |v z| ≤ 1) :
    (∃ p, Valid p d ∧ bob p = u ∧ charlie p = v) ↔ ∀ y z, leastBudget u v y z ≤ d y z := by
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩ y z
    have hd := (tv_nonneg _ _).trans (hp.budget y z)
    unfold leastBudget
    split
    · exact hd
    · next h =>
      have hz : z = !y := by simp [Bool.eq_not_iff, Ne.symm h]
      subst z
      exact max_le hd (by linarith [hp.cross y])
  · intro h
    refine (settings_iff (fun y z => (leastBudget_nonneg u v y z).trans (h y z)) u v).mpr
      ⟨hu, hv, fun y => ?_⟩
    have h' := h y (!y)
    simp [leastBudget, demand] at h'
    linarith

/-- The actual distances of a single witness attain all four lower bounds. -/
theorem simultaneous_minima (u v : Bool → ℝ) (hu : ∀ y, |u y| ≤ 1) (hv : ∀ z, |v z| ≤ 1) :
    ∃ p, Valid p (leastBudget u v) ∧ bob p = u ∧ charlie p = v ∧
      ∀ y z, tv (bc (p false y z)) (bc (p true y z)) = leastBudget u v y z := by
  obtain ⟨p, hp, hb, hc⟩ := (leastBudget_iff (d := leastBudget u v) u v hu hv).mpr
    (fun _ _ => le_rfl)
  let actual : PairLaw := fun y z => tv (bc (p false y z)) (bc (p true y z))
  have ha : Valid p actual := { hp with budget := fun _ _ => le_rfl }
  have hl := (leastBudget_iff u v hu hv).mp ⟨p, ha, hb, hc⟩
  exact ⟨p, hp, hb, hc, fun y z => le_antisymm (hp.budget y z) (hl y z)⟩

/-! ## Projection to two scores -/

/-- Split two nonnegative totals into two columns with cell capacity one and
column capacities 1+D and 1+E. The first row is a,b and the second is c,e. -/
lemma split_totals {B C D E : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 2) (hc : 0 ≤ C) (hc' : C ≤ 2)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hd₁ : D ≤ 1) (he₁ : E ≤ 1)
    (hs : B + C ≤ 2 + D + E) :
    ∃ a b c e : ℝ, a + b = B ∧ c + e = C ∧
      (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧ (0 ≤ e ∧ e ≤ 1) ∧
      a + c ≤ 1 + D ∧ b + e ≤ 1 + E := by
  let a := max 0 (max (B - 1) (B + C - 2 - E))
  have ha : 0 ≤ a := le_max_left _ _
  have ha₁ : B - 1 ≤ a := le_max_of_le_right (le_max_left _ _)
  have ha₂ : B + C - 2 - E ≤ a := le_max_of_le_right (le_max_right _ _)
  have ha₃ : a ≤ 1 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have ha₄ : a ≤ B := max_le hb (max_le (by linarith) (by linarith))
  have ha₅ : a ≤ 2 + D - C := max_le (by linarith) (max_le (by linarith) (by linarith))
  let c := max 0 (max (C - 1) (B - a + C - 1 - E))
  have h₀ : 0 ≤ c := le_max_left _ _
  have h₁ : C - 1 ≤ c := le_max_of_le_right (le_max_left _ _)
  have h₂ : B - a + C - 1 - E ≤ c := le_max_of_le_right (le_max_right _ _)
  have h₃ : c ≤ 1 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have h₄ : c ≤ C := max_le hc (max_le (by linarith) (by linarith))
  have h₅ : c ≤ 1 + D - a := max_le (by linarith) (max_le (by linarith) (by linarith))
  refine ⟨a, B - a, c, C - c, ?_, ?_, ⟨ha, ha₃⟩, ⟨?_, ?_⟩, ⟨h₀, h₃⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith


lemma signed_split {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = |s| / 2) :
    ∃ u : Bool → ℝ, 2 * both u = s ∧ |u false| = a ∧ |u true| = b := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    refine ⟨fun i => if i then b else a, ?_, abs_of_nonneg ha, abs_of_nonneg hb⟩
    change 2 * (a + b) = s
    linarith
  · rw [abs_of_nonpos h] at hs
    refine ⟨fun i => if i then -b else -a, ?_, (abs_neg a).trans (abs_of_nonneg ha),
      (abs_neg b).trans (abs_of_nonneg hb)⟩
    change 2 * (-a + -b) = s
    linarith

/-- Sharp double CHSH region. Diagonal budgets can even be zero.
The two off-diagonal budgets contribute additively. -/
theorem scores_iff (hd : ∀ y z, 0 ≤ d y z) (h₁ : d false true ≤ 1) (h₂ : d true false ≤ 1)
    (s t : ℝ) :
    (∃ p, Valid p d ∧ scoreAB p = s ∧ scoreAC p = t) ↔
      |s| ≤ 4 ∧ |t| ≤ 4 ∧ |s| + |t| ≤ 4 + 2 * (d false true + d true false) := by
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    exact hp.bounds
  · rintro ⟨hs, ht, hst⟩
    obtain ⟨a, b, c, e, hab, hce, ha, hb, hc, he, hac, hbe⟩ :=
      split_totals (B := |s| / 2) (C := |t| / 2)
        (div_nonneg (abs_nonneg _) zero_le_two) (by linarith)
        (div_nonneg (abs_nonneg _) zero_le_two) (by linarith)
        (hd false true) (hd true false) h₁ h₂ (by linarith)
    obtain ⟨u, hus, hua, hub⟩ := signed_split ha.1 hb.1 hab
    obtain ⟨v, hvt, hve, hvc⟩ := signed_split he.1 hc.1 ((add_comm e c).trans hce)
    have hu : ∀ y, |u y| ≤ 1 := by
      intro y
      cases y
      · exact hua.le.trans ha.2
      · exact hub.le.trans hb.2
    have hv : ∀ z, |v z| ≤ 1 := by
      intro z
      cases z
      · exact hve.le.trans he.2
      · exact hvc.le.trans hc.2
    have hx : ∀ y, |u y| + |v (!y)| ≤ 1 + d y (!y) := by
      intro y
      cases y
      · rw [Bool.not_false, hua, hvc]
        exact hac
      · rw [Bool.not_true, hub, hve]
        exact hbe
    obtain ⟨p, hp, hu', hv'⟩ := (settings_iff hd u v).mpr ⟨hu, hv, hx⟩
    exact ⟨p, hp, by rw [scoreAB, hu', hus], by rw [scoreAC, hv', hvt]⟩

theorem uniform_iff {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (s t : ℝ) :
    (∃ p, Valid p (fun _ _ => δ) ∧ scoreAB p = s ∧ scoreAC p = t) ↔
      |s| ≤ 4 ∧ |t| ≤ 4 ∧ |s| + |t| ≤ 4 + 4 * δ := by
  rw [scores_iff (fun _ _ => h₀) h₁ h₁, show 2 * (δ + δ) = 4 * δ by ring]


/-- Least common TV allowance among all boxes with the given scores. -/
theorem least_uniform {s t : ℝ} (hs : |s| ≤ 4) (ht : |t| ≤ 4) :
    IsLeast {δ : ℝ | ∃ p, Valid p (fun _ _ => δ) ∧ scoreAB p = s ∧ scoreAC p = t}
      (max 0 ((|s| + |t| - 4) / 4)) := by
  constructor
  · apply (uniform_iff (le_max_left _ _) (max_le (by norm_num) (by linarith)) s t).mpr
    exact ⟨hs, ht, by linarith [le_max_right (0 : ℝ) ((|s| + |t| - 4) / 4)]⟩
  · rintro δ ⟨p, hp, rfl, rfl⟩
    exact max_le ((tv_nonneg _ _).trans (hp.budget false false))
      (by linarith [hp.bounds.2.2])

lemma both_le {f : Bool → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Bool) : f i ≤ both f := by
  unfold both
  cases i
  · exact le_add_of_nonneg_right (hf _)
  · exact le_add_of_nonneg_left (hf _)

lemma tv_zero_iff (q r : PairLaw) : tv q r ≤ 0 ↔ q = r := by
  constructor
  · intro h
    funext b c
    have hc := both_le (f := fun j => |q b j - r b j|) (fun _ => abs_nonneg _) c
    have hb := both_le (f := fun i => both fun j => |q i j - r i j|)
      (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) b
    unfold tv at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [hc.trans hb] : |q b c - r b c| ≤ 0))
  · rintro rfl
    simp [tv, both]

/-- All three pair marginals are independent of the omitted input. -/
def NoSignalling (p : Box) : Prop :=
  (∀ x y z a b c, 0 ≤ p x y z a b c) ∧ (∀ x y z, mass (p x y z) = 1) ∧
  (∀ x y z z', ab (p x y z) = ab (p x y z')) ∧
  (∀ x y y' z, ac (p x y z) = ac (p x y' z)) ∧
  (∀ x x' y z, bc (p x y z) = bc (p x' y z))

theorem zero_iff : Valid p (fun _ _ => 0) ↔ NoSignalling p := by
  constructor
  · intro hp
    have h (x y z : Bool) : bc (p x y z) = bc (p true y z) := by
      cases x
      · exact (tv_zero_iff _ _).mp (hp.budget y z)
      · rfl
    exact ⟨hp.nonneg, hp.norm, fun x y z w => (hp.ab_eq x y z).trans (hp.ab_eq x y w).symm,
      fun x y w z => (hp.ac_eq x y z).trans (hp.ac_eq x w z).symm,
      fun x w y z => (h x y z).trans (h w y z).symm⟩
  · rintro ⟨hn, hm, ha, hb, hc⟩
    exact ⟨hn, hm, fun x y z => ha x y z false, fun x y z => hb x y false z,
      fun y z => (tv_zero_iff _ _).mpr (hc false true y z)⟩

/-- The no-signalling diamond in Toner's §4, including all signed scores. -/
theorem noSignalling_iff (s t : ℝ) :
    (∃ p, NoSignalling p ∧ scoreAB p = s ∧ scoreAC p = t) ↔ |s| + |t| ≤ 4 := by
  simp only [← zero_iff, uniform_iff le_rfl zero_le_one, mul_zero, add_zero]
  exact ⟨fun h => h.2.2, fun h =>
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg s], h⟩⟩

end CHSH
