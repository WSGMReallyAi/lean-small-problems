module
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

/-! # Critical endpoints and the cost of a short block
f k is the derivative of order k+1 of the scalar potential.
-/
@[expose] public section
noncomputable section
namespace RotationFloorRolle
open Set

theorem zeros {e : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (inc : StrictMono e) (crit : ∀ i, f 0 (e i) = 0)
    (der : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) (k : ℕ) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ ∀ i, t i ∈ Icc (e i) (e (i + k)) ∧ f k (t i) = 0 := by
  induction k with
  | zero => exact ⟨e, inc, fun i => ⟨⟨le_rfl, le_rfl⟩, crit i⟩⟩
  | succ k ih =>
    obtain ⟨t, st, val⟩ := ih
    have h (i : ℕ) := exists_hasDerivAt_eq_zero (f := f k) (f' := f (k + 1))
      (st (Nat.lt_succ_self i)) (fun x _ => (der k x).continuousAt.continuousWithinAt)
      ((val i).2.trans (val (i + 1)).2.symm) (fun x _ => der k x)
    choose r loc hit using h
    refine ⟨r, strictMono_nat_of_lt_succ (fun i => (loc i).2.trans (loc (i + 1)).1), ?_⟩
    intro i
    refine ⟨⟨(val i).1.1.trans (loc i).1.le, ?_⟩, hit i⟩
    rw [show i + k.succ = i + 1 + k by omega]
    exact (loc i).2.le.trans (val (i + 1)).1.2

theorem bound {f : ℕ → ℝ → ℝ} {a b B : ℝ}
    (der : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x)
    (ab : a ≤ b) (p : 0 ≤ B) (n k : ℕ)
    (root : ∀ j, k ≤ j → j < k + n → ∃ t ∈ Icc a b, f j t = 0)
    (top : ∀ x ∈ Icc a b, |f (k + n) x| ≤ B) :
    ∀ x ∈ Icc a b, |f k x| ≤ B * (b - a) ^ n := by
  induction n generalizing k with
  | zero => simpa using top
  | succ n ih =>
    have eq : k + 1 + n = k + n.succ := by omega
    have h := ih (k + 1) (fun j hj h => root j (by omega) (by omega)) (by rw [eq]; exact top)
    obtain ⟨t, ht, zero⟩ := root k le_rfl (by omega)
    intro x hx
    have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f k) (f' := f (k + 1)) (C := B * (b - a) ^ n)
      (fun y _ => (der k y).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy)
      (convex_Icc _ _) ht hx
    rw [zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at m
    rw [pow_succ, ← mul_assoc]
    exact m.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩)
        (mul_nonneg p (pow_nonneg (sub_nonneg.mpr ab) n)))

theorem width {e : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (inc : StrictMono e) (crit : ∀ i, f 0 (e i) = 0)
    (der : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x)
    (i n : ℕ) {B C : ℝ} (p : 0 ≤ B)
    (top : ∀ x ∈ Icc (e i) (e (i + n)), |f (n + 1) x| ≤ B)
    (bend : ∃ x ∈ Icc (e i) (e (i + n)), 32 * f 1 x ≤ -C ^ 2) :
    C ^ 2 ≤ 32 * B * (e (i + n) - e i) ^ n := by
  have h := bound der (inc.monotone (Nat.le_add_right i n)) p n 1
    (by
      intro j _ hj
      obtain ⟨t, _, loc⟩ := zeros inc crit der j
      exact ⟨t i, ⟨(loc i).1.1, (loc i).1.2.trans (inc.monotone (by omega))⟩, (loc i).2⟩)
    (by rw [Nat.add_comm 1 n]; exact top)
  obtain ⟨x, hx, eq⟩ := bend
  linarith [(abs_le.mp (h x hx)).1]

end RotationFloorRolle
