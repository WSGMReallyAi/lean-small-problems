module
public import LeanSmallProblems.CalibrationBounds

/-! Normalized design for two policies under exact calibration.
The factors compare the numerator and denominator in Calibration.optimal.
See notes/calibration-round2.md for the minimax interpretation. -/
@[expose] public section
noncomputable section
namespace Calibration.Design

/-- First weight a, second weight 1-a. -/
def eff (m a : ℝ) := a * m + (1 - a) * (1 - m)

theorem range {m a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    min m (1 - m) ≤ eff m a ∧ eff m a ≤ 1 - min m (1 - m) := by
  have h := min_le_left m (1 - m)
  have g := min_le_right m (1 - m)
  have t := sub_nonneg.mpr ha'
  unfold eff
  constructor
  · linarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left g t]
  · linarith [mul_le_mul_of_nonneg_left h t, mul_le_mul_of_nonneg_left g ha]

/-- The determinant is bounded by the same separation times either row sum
of the inverse numerator. -/
theorem independent {a b p q r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : a ≤ p ∧ p ≤ 1 - a) (hr : a ≤ r ∧ r ≤ 1 - a)
    (hq : b ≤ q ∧ q ≤ 1 - b) (hs : b ≤ s ∧ s ≤ 1 - b) :
    |p * s - q * r| ≤ (1 - a - b) * (q + s) ∧
    |p * s - q * r| ≤ (1 - a - b) * (p + r) := by
  have aux {l k x y z w : ℝ} (hk : 0 ≤ k)
      (xx : l ≤ x ∧ x ≤ 1 - l) (zz : l ≤ z ∧ z ≤ 1 - l)
      (yy : k ≤ y ∧ y ≤ 1 - k) (ww : k ≤ w ∧ w ≤ 1 - k) :
      x * w - y * z ≤ (1 - l - k) * (y + w) := by
    linarith [mul_le_mul_of_nonneg_right xx.2 (hk.trans ww.1),
      mul_le_mul_of_nonneg_left zz.1 (hk.trans yy.1),
      mul_le_mul_of_nonneg_left ww.2 hk,
      mul_le_mul_of_nonneg_right yy.1 (hk.trans (yy.1.trans yy.2))]
  constructor <;> apply abs_le.mpr
  · constructor
    · linarith [aux hb hr hp hs hq]
    · exact aux hb hp hr hq hs
  · constructor
    · linarith [aux ha hq hs hp hr]
    · linarith [aux ha hs hq hr hp]

theorem endpoints (a b : ℝ) :
    (1 - a) * (1 - b) - b * a = 1 - a - b ∧
    (1 - a) + a = 1 ∧ b + (1 - b) = 1 := by
  constructor
  · ring
  · constructor <;> ring

theorem shared {m n a d : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hn : 0 ≤ n) (hn' : n ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    |eff m a * eff n d - eff n a * eff m d| ≤ |m - n| * (eff n a + eff n d) ∧
    |eff m a * eff n d - eff n a * eff m d| ≤ |m - n| * (eff m a + eff m d) := by
  have aux {x : ℝ} (h : 0 ≤ x) (g : x ≤ 1) : |a - d| ≤ eff x a + eff x d := by
    unfold eff
    rw [abs_le]
    constructor
    · linarith [mul_nonneg h ha, mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr hd')]
    · linarith [mul_nonneg h hd, mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr ha')]
  have e : eff m a * eff n d - eff n a * eff m d = (m - n) * (a - d) := by
    unfold eff
    ring
  rw [e, abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (aux hn hn') (abs_nonneg _),
    mul_le_mul_of_nonneg_left (aux hm hm') (abs_nonneg _)⟩

theorem shared_endpoints (m n : ℝ) :
    eff m 1 * eff n 0 - eff n 1 * eff m 0 = m - n ∧
    eff m 1 + eff m 0 = 1 ∧ eff n 1 + eff n 0 = 1 := by
  unfold eff
  constructor
  · ring
  · constructor <;> ring

/-! Unit parity budgets and possibly unequal absolute bias budgets.
After swapping rates within groups, m = 1/2 + d and
(x,y) = (t/2 + h,t/2 - h), so bias = h - d*t.
These lemmas concern normalized LP coordinates, before scaling to laws. -/

/-- Common-total witness for every normalized policy. -/
theorem universal_witness {a b t u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : a ≤ 1 / 2) (hub : b ≤ 1 / 2) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ca : a * t ≤ 1 + u) (cb : b * t ≤ 1 + v) (cab : (a + b) * t ≤ 1 + u + v) :
    ∃ h k : ℝ, (0 ≤ h ∧ h ≤ t / 2) ∧ (0 ≤ k ∧ k ≤ t / 2) ∧
      |h - a * t| ≤ u ∧ |k - b * t| ≤ v ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x * h - y * k| ≤ 1 := by
  have aux {d e : ℝ} (hd : 0 ≤ d) (hi : d ≤ 1 / 2) (he : 0 ≤ e) :
      (0 ≤ max 0 (d * t - e) ∧ max 0 (d * t - e) ≤ t / 2) ∧
      |max 0 (d * t - e) - d * t| ≤ e := by
    have h := mul_le_mul_of_nonneg_right hi ht
    have g := mul_nonneg hd ht
    refine ⟨⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩, ?_⟩
    rw [abs_le]
    exact ⟨by linarith [le_max_right (0 : ℝ) (d * t - e)],
      sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
  obtain ⟨p, r⟩ := aux ha hua hu
  obtain ⟨q, s⟩ := aux hb hub hv
  refine ⟨_, _, p, q, r, s, fun x y hx hy => (abs_sub _ _).trans ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg p.1, abs_of_nonneg q.1]
  refine (add_le_add (mul_le_mul_of_nonneg_right hx p.1)
    (mul_le_mul_of_nonneg_right hy q.1)).trans ?_
  rw [one_mul, one_mul]
  rw [← le_sub_iff_add_le]
  apply max_le <;> rw [le_sub_comm] <;> apply max_le <;> linarith

/-- Policies compare x1 with y2 and y1 with x2. -/
theorem crossed {a b t s h k u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : a ≤ 1 / 2) (hub : b ≤ 1 / 2)
    (e : |h - a * t| ≤ u) (f : |k - b * s| ≤ v)
    (p : |(t / 2 + h) - (s / 2 - k)| ≤ 1) (q : |(t / 2 - h) - (s / 2 + k)| ≤ 1) :
    (a + b) * t ≤ 1 + u + v ∧ (a + b) * s ≤ 1 + u + v := by
  rw [abs_le] at e f p q
  rcases le_total s t with l | l
  · constructor <;> linarith [mul_le_mul_of_nonneg_left l ha,
      mul_le_mul_of_nonneg_right hub (sub_nonneg.mpr l)]
  · constructor <;> linarith [mul_le_mul_of_nonneg_left l hb,
      mul_le_mul_of_nonneg_right hua (sub_nonneg.mpr l)]

/-- Compare both rates in one group to the average in the other. -/
theorem centered {a t s h u : ℝ} (ha : 0 ≤ a) (hua : a ≤ 1 / 2)
    (e : |h - a * t| ≤ u)
    (p : |(t / 2 + h) - s / 2| ≤ 1) (q : |(t / 2 - h) - s / 2| ≤ 1) :
    a * t ≤ 1 + u ∧ a * s ≤ 1 + u := by
  rw [abs_le] at e p q
  have hx : a * t ≤ 1 + u := by linarith
  refine ⟨hx, ?_⟩
  rcases le_total s t with l | l
  · exact (mul_le_mul_of_nonneg_left l ha).trans hx
  · linarith [mul_le_mul_of_nonneg_right hua (sub_nonneg.mpr l)]

/-- Shared costs. Write x_i = m_i*t_i + r_i, y_i = t_i - x_i.
The two extreme comparisons of x and y bound both totals. -/
theorem shared_control {m n t s r q u v : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hn : 0 ≤ n) (hn' : n ≤ 1)
    (hr : |r| ≤ u) (hq : |q| ≤ v)
    (hx : |(m * t + r) - (n * s + q)| ≤ 1)
    (hy : |((1 - m) * t - r) - ((1 - n) * s - q)| ≤ 1) :
    (m - n) * t ≤ 1 + u + v ∧ (m - n) * s ≤ 1 + u + v := by
  rw [abs_le] at hr hq hx hy
  have ex := hx.2
  have ey : -(((1 - m) * t - r) - ((1 - n) * s - q)) ≤ 1 := by linarith
  have both (a : ℝ) (h : 0 ≤ a) (g : a ≤ 1) :=
    add_le_add (mul_le_mul_of_nonneg_left ex (sub_nonneg.mpr g))
      (mul_le_mul_of_nonneg_left ey h)
  constructor
  · linarith [both n hn hn']
  · linarith [both m hm hm']

theorem shared_witness {m n t u v : ℝ} (hm : m ≤ 1) (hn : 0 ≤ n)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (e : (m - n) * t = 1 + u + v) :
    0 ≤ m * t - u ∧ m * t - u ≤ t ∧ 0 ≤ n * t + v ∧ n * t + v ≤ t ∧
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      |a * ((m * t - u) - (n * t + v)) +
        (1 - a) * ((t - (m * t - u)) - (t - (n * t + v)))| ≤ 1 := by
  have p := mul_nonneg hn ht
  have q := mul_le_mul_of_nonneg_right hm ht
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro a ha hb
  rw [show m * t - u - (n * t + v) = 1 by linarith,
    show t - (m * t - u) - (t - (n * t + v)) = -1 by linarith, abs_le]
  constructor <;> linarith

end Calibration.Design
