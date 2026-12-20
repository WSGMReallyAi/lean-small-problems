module

public import LeanSmallProblems.FairAffineDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer boundary of the union of two unconditional EFk + PO
criteria has just two finite contacts and one limiting slope. -/
@[expose] public section
namespace FairMany.Affine
variable {s d k : ℕ} {x y : ℝ}

/-- The population is s + 2. -/
def turn (s : ℕ) := 2 * s * (s + 1) + 7
def corner (s : ℕ) := (2 * s + 1) * (s * (s + 1) + 3) + s + 1

def certified (s d k : ℕ) :=
  (d ≤ k ∧ peak (s + 2) d * (d + 1 - peak (s + 2) d) ≤ k + 2) ∨
    (2 * s + 1) * d + 2 ≤ 2 * k

lemma turn_id (s : ℕ) :
    2 * corner s = (2 * s + 1) * turn s + 1 ∧
    corner s + 3 + (s + 1) * s = (s + 1) * turn s ∧
    2 * (s + 1) ≤ turn s := by
  unfold corner turn
  exact ⟨by ring,by ring,by nlinarith⟩

lemma contact {b : ℕ} (h : 2 * (s + 1) ≤ b) :
    peak (s + 2) b = s + 1 := by
  unfold peak; omega

namespace Hull

variable {D K z : ℕ}

/-- A product bound together with a linear bound of adjustable intercept. -/
def accept (z s d k : ℕ) :=
  (d ≤ k ∧ peak (s + 2) d * (d + 1 - peak (s + 2) d) ≤ k + 2) ∨
    (2 * s + 1) * d + 2 ≤ 2 * k + z

abbrev Contact (s z D K : ℕ) :=
  2 * K + z = (2 * s + 1) * D + 1 ∧
    K + 3 + (s + 1) * s = (s + 1) * D ∧ 2 * (s + 1) ≤ D

lemma ray_fails (idn : Contact s z D K) (v : ℕ) :
    ¬ accept z s (D + 2 * v) (K + (2 * s + 1) * v) := by
  obtain ⟨r,h,p⟩ := idn
  unfold accept
  rw [contact (by omega : 2 * (s + 1) ≤ D + 2 * v)]
  have e : D + 2 * v + 1 - (s + 1) + s = D + 2 * v := by omega
  have t := congrArg ((s + 1) * ·) e
  rw [Nat.mul_add (s + 1) _ s] at t
  push Not
  constructor
  · intro _
    nlinarith
  nlinarith

lemma unit_fails (zs : z ≤ s) (hs : 1 ≤ s) : ¬ accept z s 2 1 := by
  unfold accept; omega

/-- Every small rejected point is below the chord from (2,1) to
(turn,corner), by interpolation for the active quadratic branch. -/
lemma small_hull (idn : Contact s z D K) (hs : 1 ≤ s) (bad : ¬ accept z s d k) (hk : 0 < k)
    (le : d ≤ D) :
    2 ≤ d ∧ ((D : ℝ) - 2) * ((k : ℝ) - 1) ≤
      ((d : ℝ) - 2) * ((K : ℝ) - 1) := by
  obtain ⟨r,h,p⟩ := idn
  unfold accept at bad
  push Not at bad
  let q := peak (s + 2) d
  have qle : q ≤ s + 1 := by unfold q peak; omega
  have dq : q ≤ d + 1 := by unfold q peak; omega
  have low : 2 ≤ d := by
    by_contra! z
    have b := bad.1 (by omega)
    unfold peak at b
    rcases (show d = 0 ∨ d = 1 by omega) with e | e <;> rw [e] at b <;>
      simp at b
  refine ⟨low,?_⟩
  have lt : 2 < D := by omega
  have large : D ≤ K + 1 := by nlinarith [Nat.le_mul_of_pos_left D hs]
  have k1 : (D : ℝ) ≤ K + 1 := by exact_mod_cast large
  have dl : (2 : ℝ) ≤ d := by exact_mod_cast low
  have dr : (d : ℝ) ≤ D := by exact_mod_cast le
  have tl : (2 : ℝ) < D := by exact_mod_cast lt
  by_cases dk : d ≤ k
  · have atd : (k : ℝ) ≤ q * ((d : ℝ) + 1 - q) - 3 := by
      have e := bad.1 dk
      change k + 2 < q * (d + 1 - q) at e
      have f := Nat.cast_le (α := ℝ) |>.mpr (show k + 3 ≤ q * (d + 1 - q) by omega)
      rw [Nat.cast_mul,Nat.cast_sub dq] at f
      push_cast at f
      linarith
    have right : (q : ℝ) * ((D : ℝ) + 1 - q) - 3 ≤ K := by
      have h' := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at h'
      have c : (q : ℝ) ≤ s + 1 := by exact_mod_cast qle
      have t : 2 * ((s : ℝ) + 1) ≤ D := by exact_mod_cast p
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1 - (q : ℝ))
        (by linarith : (0 : ℝ) ≤ D - (s : ℝ) - q)]
    have left : (q : ℝ) * (3 - (q : ℝ)) - 3 ≤ 1 := by
      nlinarith [sq_nonneg ((q : ℝ) - 3 / 2)]
    linarith [mul_le_mul_of_nonneg_left atd (sub_nonneg.mpr tl.le),
      mul_le_mul_of_nonneg_left left (sub_nonneg.mpr dr),
      mul_le_mul_of_nonneg_left right (sub_nonneg.mpr dl)]
  have e : (k : ℝ) + 1 ≤ d := by exact_mod_cast (by omega : k + 1 ≤ d)
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr tl.le),
    mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr dl)]

def envelope (s D K : ℕ) (x y : ℝ) :=
  x + y < 2 ∧ x + y * K < D ∧ y * (2 * (s : ℝ) + 1) ≤ 2

theorem envelope_iff (idn : Contact s z D K) (zs : z ≤ s) (hs : 1 ≤ s) :
    envelope s D K x y ↔
      ∀ d k : ℕ, 0 < k → (d : ℝ) ≤ x + y * k → accept z s d k := by
  constructor
  · rintro ⟨l,r,v⟩ d k hk b
    by_contra bad
    have lt : 2 < D := by have := idn.2.2; omega
    have tl : (2 : ℝ) < D := by exact_mod_cast lt
    have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have lo : (2 : ℝ) ≤ d := by
      by_cases le : d ≤ D
      · exact_mod_cast (small_hull idn hs bad hk le).1
      exact_mod_cast (by omega : 2 ≤ d)
    have yp : 0 < y := by
      by_contra! z
      nlinarith
    rcases le_total d (D) with sm | lg
    · have h := (small_hull idn hs bad hk sm).2
      have dr : (d : ℝ) ≤ D := by exact_mod_cast sm
      rcases lo.eq_or_lt with eq | e
      · have f : (k : ℝ) ≤ 1 := by nlinarith
        nlinarith
      linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr tl.le),
        mul_le_mul_of_nonneg_left h yp.le, mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr dr),
        mul_lt_mul_of_pos_left r (sub_pos.mpr e)]
    have big : (D : ℝ) ≤ d := by exact_mod_cast lg
    have cost : 2 * k + z ≤ (2 * s + 1) * d + 1 := by
      unfold accept at bad
      omega
    have w := Nat.cast_le (α := ℝ) |>.mpr cost
    have u := congrArg (Nat.cast : ℕ → ℝ) (idn).1
    push_cast at w u
    linarith [mul_le_mul_of_nonneg_left w yp.le,congrArg (y * ·) u,
      mul_le_mul_of_nonneg_right v (sub_nonneg.mpr big)]
  intro h
  have hit (t : ℕ) :
      x + y * ((K : ℝ) + (2 * (s : ℝ) + 1) * t) < D + 2 * (t : ℝ) := by
    by_contra! e
    have pos : 0 < K := by nlinarith [idn.1,idn.2.2]
    exact ray_fails idn t (h _ _ (by omega) (by push_cast; linarith))
  have u : x + y < 2 := by
    by_contra! b
    exact unit_fails zs hs (h _ _ (by omega) (by push_cast; linarith))
  have v : y * (2 * (s : ℝ) + 1) - 2 ≤ 0 := by
    apply per_unit (y := D - x - y * K)
    intro t _
    linarith [hit t]
  exact ⟨u,by simpa using hit 0,by linarith⟩

end Hull

lemma ray_fails (v : ℕ) :
    ¬ certified s (turn s + 2 * v) (corner s + (2 * s + 1) * v) :=
  Hull.ray_fails (s := s) (z := 0) (D := turn s) (K := corner s) (turn_id s) v

lemma unit_fails (hs : 1 ≤ s) : ¬ certified s 2 1 :=
  Hull.unit_fails (Nat.zero_le s) hs

lemma small_hull (hs : 1 ≤ s) (bad : ¬ certified s d k) (hk : 0 < k)
    (le : d ≤ turn s) :
    2 ≤ d ∧ ((turn s : ℝ) - 2) * ((k : ℝ) - 1) ≤
      ((d : ℝ) - 2) * ((corner s : ℝ) - 1) :=
  Hull.small_hull (z := 0) (turn_id s) hs bad hk le

def envelope (s : ℕ) (x y : ℝ) :=
  x + y < 2 ∧ x + y * corner s < turn s ∧ y * (2 * (s : ℝ) + 1) ≤ 2

theorem envelope_iff (hs : 1 ≤ s) :
    envelope s x y ↔
      ∀ d k : ℕ, 0 < k → (d : ℝ) ≤ x + y * k → certified s d k :=
  Hull.envelope_iff (turn_id s) (Nat.zero_le s) hs

/-- Applies directly to the original problem, without extra hypotheses
on how agents rank incomparable bundles. -/
theorem envelope_fair {a c : ℝ} (hs : 1 ≤ s)
    (p : envelope s ((a - 1) * (s + 2 : ℝ)) (c - 1))
    {m : ℕ} (hk : 0 < k) (b : (m : ℝ) ≤ a * (s + 2 : ℝ) + c * k) :
    Universal (s + 2) m k := by
  by_cases low : m ≤ s + 2 + k + 1
  · exact small_surplus (by omega) hk low
  let d := m - (s + 2 + k)
  have e : m = s + 2 + k + d := by unfold d; omega
  have r := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at r
  have z := (envelope_iff hs).mp p d k hk (by linarith)
  apply (uniform_cover_iff k).mpr
  intro u v
  rcases z with ⟨le,t⟩ | t
  · exact peak_surplus v hk le (by simpa using t) (by simp; omega)
  exact Atlas.Joint.surplus v (by simp) hk (d := d) (by simp; omega)
    (by rw [Nat.card_fin,show 2 * (s + 2) - 3 = 2 * s + 1 by omega]; exact t)

end FairMany.Affine
