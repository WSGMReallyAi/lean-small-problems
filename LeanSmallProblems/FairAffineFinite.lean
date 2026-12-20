module

public import LeanSmallProblems.FairAffinePlane
import Mathlib.Tactic.Linarith

/-! Exact simultaneous coefficient region, all positive budgets and
populations, for any finite number of tests at least three. -/
@[expose] public section
namespace FairMany.Affine
open Atlas.Joint
variable {a c : ℝ} {r n k d : ℕ}

/-- The second inequality comes from large multiples. The last
strict inequality is the first short budget. -/
def cuts (r : ℕ) (a c : ℝ) :=
  a ≤ 1 ∧ (c - 1) * (r - 2 : ℝ) ≤ 1 ∧
    (if r = 3 then c - 2 < (1 - a) * r else (c - 1) * (r - 3 : ℝ) < (1 - a) * r)

lemma escape (hr : 3 ≤ r) (hn : 3 ≤ n) (hk : 0 < k) (p : cuts r a c)
    (b : (1 - a) * n + d ≤ (c - 1) * k) :
    (r - 2) * d + (min r n - 3) < k := by
  obtain ⟨ha,sl,short⟩ := p
  have nn : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have kk : (0 : ℝ) < k := by exact_mod_cast hk
  have dd := Nat.cast_nonneg (α := ℝ) d
  have w := mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg (α := ℝ) n)
  have pos : 0 ≤ c - 1 := by nlinarith
  by_contra! le
  have bound : (k : ℝ) ≤ (r - 2 : ℝ) * d + (min (r : ℝ) n - 3) := by
    have raw := (show k + 2 * d + 3 ≤ r * d + min r n by
      have e : (r - 2) * d + 2 * d = r * d := by rw [← Nat.add_mul]; congr; omega
      omega)
    have raw' := Nat.cast_le (α := ℝ) |>.mpr raw
    push_cast at raw'
    linarith
  have less := mul_le_mul_of_nonneg_left bound pos
  have slope := mul_le_mul_of_nonneg_right sl dd
  split at short
  · subst r
    rw [min_eq_left (by simpa using nn : ((3 : ℕ) : ℝ) ≤ n)] at bound
    norm_num at bound short sl
    have h := mul_le_mul_of_nonneg_left nn (sub_nonneg.mpr ha)
    have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have kd : (k : ℝ) ≤ d := by exact_mod_cast bound
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - c) (sub_nonneg.mpr one)]
  have edge : (c - 1) * (min (r : ℝ) n - 3) < (1 - a) * n := by
    rcases le_total (r : ℝ) n with z | z
    · rw [min_eq_left z]
      exact short.trans_le (mul_le_mul_of_nonneg_left z (sub_nonneg.mpr ha))
    rw [min_eq_right z]
    apply lt_of_mul_lt_mul_left _ (by linarith : (0 : ℝ) ≤ r)
    have h := mul_lt_mul_of_pos_right short (by linarith : (0 : ℝ) < n)
    have g := mul_le_mul_of_nonneg_left z pos
    linarith
  linarith

variable {T : Type*} [Fintype T]

theorem lower (h : 3 ≤ Fintype.card T) (p : cuts (Fintype.card T) a c) :
    region T a c := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  intro n m k hn hk b
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  by_cases low : m < n + k
  · exact below hk hn low
  let d := m - (n + k)
  have sz : m = n + k + d := by unfold d; omega
  have size : Nat.card (Fin m) = Nat.card (Fin n) + (k + d) := by simp; omega
  have sb : (1 - a) * n + d ≤ (c - 1) * k := by
    have e : (m : ℝ) = n + (k : ℝ) + d := by exact_mod_cast sz
    linarith
  by_cases pop : 3 ≤ n
  · have e := escape h pop hk p sb
    by_cases le : Fintype.card T ≤ n
    · rw [min_eq_left le] at e
      apply (sharp h (by simpa using le) size).mpr
      rw [show k + d + 1 - k = d + 1 by omega,Nat.mul_add,Nat.mul_one]
      omega
    rw [min_eq_right (by omega)] at e
    apply (enough (by simpa using pop) (k := k) (d := d)
      (by simpa using sz : Nat.card (Fin m) = Nat.card (Fin n) + k + d) ?_).gives
    rw [Nat.card_fin,Nat.mul_add,Nat.mul_one]
    have y := Nat.mul_le_mul_right d (show n - 2 + 1 ≤ Fintype.card T - 2 by omega)
    rw [Nat.add_mul,Nat.one_mul] at y
    omega
  have hc : c ≤ 2 := by
    have : (3 : ℝ) ≤ Fintype.card T := by exact_mod_cast h
    nlinarith [p.2.1]
  have cap : k + d ≤ 4 * k + 1 := by
    have l : (d : ℝ) ≤ k := by
      nlinarith [mul_nonneg (sub_nonneg.mpr p.1) (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) k]
    have : d ≤ k := by exact_mod_cast l
    omega
  intro u z X x l j O f
  exact small_population z (by simp; omega) size hk cap x l f

theorem upper (h : 3 ≤ Fintype.card T) (g : region T a c) :
    cuts (Fintype.card T) a c := by
  classical
  let r := Fintype.card T
  have hr : 3 ≤ r := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool ≤ Fintype.card T by simp; omega)
  have ha := (pair.mp (g.pull f)).1
  have bad (k d : ℕ) (hk : 0 < k) (le : k < (r - 2) * (d + 1)) :
      (c - 1) * k < (1 - a) * r + d := by
    by_contra! b
    have z := g r (r + k + d) k (by omega) hk (by push_cast; linarith)
    have x := (sharp (I := Fin r) (G := Fin (r + k + d)) h (by simp [r])
      (q := k + d) (by simp [Nat.add_assoc])).mp z
    rw [show k + d + 1 - k = d + 1 by omega] at x
    exact le.not_ge x
  have sl : (c - 1) * (r - 2 : ℝ) - 1 ≤ 0 := by
    apply per_unit (y := (1 - a) * r)
    intro t ht
    have e := bad ((r - 2) * t) t (Nat.mul_pos (by omega) ht)
      (by rw [Nat.mul_add,Nat.mul_one]; omega)
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ r)] at e
    norm_num at e
    linarith
  refine ⟨ha,sub_nonpos.mp sl,?_⟩
  change if r = 3 then _ else _
  split
  · have z := bad 1 1 (by omega) (by rw [Nat.mul_add,Nat.mul_one]; omega)
    norm_num at z
    unfold r at *; linarith
  have z := bad (r - 3) 0 (by omega) (by rw [Nat.mul_one]; omega)
  rw [Nat.cast_sub hr] at z
  simpa [r] using z

theorem finite_iff (h : 3 ≤ Fintype.card T) :
    region T a c ↔ cuts (Fintype.card T) a c := ⟨upper h, lower h⟩

end FairMany.Affine
