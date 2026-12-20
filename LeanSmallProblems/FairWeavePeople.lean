module

public import LeanSmallProblems.FairWeaveHull
import Mathlib.Tactic.Linarith

/-! Fixed population, all positive budgets. -/
@[expose] public section
namespace FairMany.Affine
open Atlas.Joint
variable {T : Type*} {a c x y : ℝ} {n m k d s : ℕ}

def byPeople (T : Type*) (n : ℕ) (a c : ℝ) :=
  ∀ m k : ℕ, 0 < k → (m : ℝ) ≤ a * n + c * k → tests T n m k

def byBudget (T : Type*) (k : ℕ) (a c : ℝ) :=
  ∀ n m : ℕ, 0 < n → (m : ℝ) ≤ a * n + c * k → tests T n m k

def steps (s : ℕ) (x y : ℝ) :=
  y * s ≤ 1 ∧ (if s = 1 then x + y < 1 else x + y < 0 ∧ x + y * (s - 1 : ℝ) < 0)

lemma steps_iff (hs : 1 ≤ s) :
    steps s x y ↔ ∀ d k : ℕ, 0 < k → k < s * (d + 1) → x + y * k < d := by
  unfold steps
  constructor
  · rintro ⟨cap,h⟩ d k hk b
    have l : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have r := Nat.cast_le (α := ℝ) |>.mpr (show k + 1 ≤ s * (d + 1) by omega)
    push_cast at r
    have z := Nat.cast_nonneg (α := ℝ) d
    split at h
    · subst s
      norm_num at r cap
      nlinarith [Nat.cast_le (α := ℝ) |>.mpr r]
    rcases le_total y 0 with p|p
    · nlinarith [h.1]
    linarith [h.2,mul_le_mul_of_nonneg_left r p,mul_le_mul_of_nonneg_right cap z]
  intro h
  have slope : y * s - 1 ≤ 0 := by
    apply per_unit (y := -x)
    intro t ht
    have p := h t (s * t) (by positivity) (by rw [Nat.mul_add]; omega)
    push_cast at p
    linarith
  refine ⟨by linarith,?_⟩
  split
  · simpa using h 1 1 (by omega) (by omega)
  have b := h 0 (s - 1) (by omega) (by omega)
  rw [Nat.cast_sub hs] at b
  exact ⟨by simpa using h 0 1 (by omega) (by omega),by simpa using b⟩

theorem fixed_people [Fintype T] (r : 3 ≤ Fintype.card T) (le : Fintype.card T ≤ n) :
    byPeople T n a c ↔ steps (Fintype.card T - 2) ((a - 1) * n) (c - 1) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have each (m k d : ℕ) (size : m = n + k + d) :
      tests T n m k ↔ (Fintype.card T - 2) * (d + 1) ≤ k := by
    unfold tests
    rw [sharp r (by simpa using le) (q := k + d) (by simp; omega : Nat.card (Fin m) =
      Nat.card (Fin n) + (k + d)),show k + d + 1 - k = d + 1 by omega]
  rw [steps_iff (by omega : 1 ≤ Fintype.card T - 2)]
  constructor
  · intro p d k hk z
    by_contra! b
    exact z.not_ge ((each _ k d rfl).mp (p _ k hk (by push_cast; linarith)))
  intro h m k hk b
  by_cases sm : m < n + k
  · exact below hk (by omega) sm
  let d := m - (n + k)
  have size : m = n + k + d := by unfold d; omega
  apply (each m k d size).mpr
  by_contra! fail
  have eq := congrArg (Nat.cast : ℕ → ℝ) size
  push_cast at eq
  linarith [h d k hk fail]

/-- No special assumptions on the model, including how indifferences are handled. -/
theorem plane_mix {P : ℕ → ℕ → ℕ → Prop} {t : ℝ}
    (p : plane P a c) (q : plane P x y) (lo : 0 ≤ t) (hi : t ≤ 1) :
    plane P (t * a + (1-t) * x) (t * c + (1-t) * y) := by
  intro n m k hn hk b
  rcases le_total (a * n + c * k) (x * n + y * k) with f | f
  · exact q _ _ _ hn hk (by linarith [mul_le_mul_of_nonneg_left f lo])
  exact p _ _ _ hn hk (by linarith [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hi)])

theorem plane_down {P : ℕ → ℕ → ℕ → Prop} (p : plane P a c) (u : x ≤ a) (v : y ≤ c) :
    plane P x y := by
  intro n m k hn hk b
  exact p _ _ _ hn hk (b.trans (add_le_add
    (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg _))))

end FairMany.Affine
