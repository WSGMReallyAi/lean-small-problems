module

public import LeanSmallProblems.FairAffineFamily
import Mathlib.Tactic.Linarith

/-! Real coefficients. We compare integer supply to the real line
directly, so equality at a first failure is always excluded. -/
@[expose] public section
namespace FairMany.Affine
open Atlas.Joint

def plane (P : ℕ → ℕ → ℕ → Prop) (a c : ℝ) :=
  ∀ n m k : ℕ, 0 < n → 0 < k → (m : ℝ) ≤ a * n + c * k → P n m k

def tests (T : Type*) (n m k : ℕ) := guarantee (Fin n) (Fin m) T k

abbrev region (T : Type*) := plane (tests T)
abbrev fair := plane Universal

variable {T S : Type*} {a c : ℝ}

lemma per_unit {b y : ℝ} (h : ∀ t : ℕ, 0 < t → b * t < y) : b ≤ 0 := by
  by_contra! pos
  obtain ⟨t,ht⟩ := exists_nat_gt (y / b)
  have := (div_lt_iff₀ pos).mp ht
  have bnd := h (t + 1) (by omega)
  push_cast at bnd
  linarith

lemma region.pull [Nonempty S] (e : S ↪ T) (p : region T a c) : region S a c :=
  fun n m k hn hk b ↦ Atlas.Joint.pull e (p n m k hn hk b)

lemma region.single [Nonempty T] [Subsingleton T] : region T a c :=
  fun _ _ _ _ _ _ _ m _ x l _ _ f ↦ Atlas.Joint.single m x l f

theorem pair : region Bool a c ↔ a ≤ 1 ∧ c ≤ 4 := by
  have fail (g : region Bool a c) (n k : ℕ) (hn : 2 ≤ n) (hk : 0 < k) :
      a * n + c * k < (n : ℝ) + 4 * k + 2 := by
    by_contra! z
    have b := (two_iff (I := Fin n) (G := Fin (n + (4 * k + 2))) (by simpa using hn)
      (q := 4 * k + 2) (by simp) hk).mp (g _ _ _ (by omega) hk (by push_cast; linarith))
    omega
  constructor
  · intro g
    have ha : a - 1 ≤ 0 := by
      apply per_unit (y := 8 - 2 * a - c)
      intro t ht
      have h := fail g (t + 2) 1 (by omega) (by omega)
      push_cast at h
      linarith
    have hc : c - 4 ≤ 0 := by
      apply per_unit (y := 4 - 2 * a)
      intro t ht
      have h := fail g 2 t le_rfl ht
      push_cast at h
      linarith
    constructor <;> linarith
  rintro ⟨ha,hc⟩ n m k hn hk b
  have le : m ≤ n + 4 * k + 1 := by
    have l : (m : ℝ) ≤ n + 4 * (k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    have : m ≤ n + 4 * k := by exact_mod_cast l
    omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact (across_two hk).mpr (le_refl _) (Fin n) (Fin m) (by simpa [Nat.add_assoc] using le)

theorem arity_two [Fintype T] (h : Fintype.card T = 2) :
    region T a c ↔ a ≤ 1 ∧ c ≤ 4 := by
  let e : T ≃ Bool := Fintype.equivOfCardEq (by simp [h])
  have : Nonempty T := ⟨e.symm true⟩
  rw [← pair]
  exact ⟨region.pull e.symm.toEmbedding,region.pull e.toEmbedding⟩

lemma below [Nonempty T] {p m k : ℕ} (hk : 0 < k) (n : 0 < p) (b : m < p + k) : tests T p m k := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp n
  intro u v X x l j O f
  obtain ⟨Y,y,e,_,w,z⟩ := small hk v (by simpa using b) X x l j O f
  exact ⟨Y,y,e,w (room x l),z⟩

end FairMany.Affine
