module

public import LeanSmallProblems.FairAffineFinite
import Mathlib.Tactic.Linarith

/-! The exact plane for unrestricted simultaneous tests, for a fixed
infinite index type, and for all finite nonempty lists. -/
@[expose] public section
namespace FairMany.Affine
open Atlas.Joint
variable {T : Type*} {a c : ℝ}

theorem infinite [Infinite T] :
    region T a c ↔ a ≤ 1 ∧ c ≤ 1 ∧ (a < 1 ∨ c < 1) := by
  constructor
  · intro p
    have each (r : ℕ) (h : 3 ≤ r) : cuts r a c := by
      have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
      have z : region (Fin r) a c := fun n m k x y b ↦ finite_pull (p n m k x y b)
      simpa using upper (by simpa using h) z
    have cap : c - 1 ≤ 0 := by
      apply per_unit (y := 2)
      intro t _
      have z := (each (t + 3) (by omega)).2.1
      push_cast at z
      by_cases b : c ≤ 1
      · nlinarith [Nat.cast_nonneg (α := ℝ) t]
      linarith
    have f := each 4 (by omega)
    unfold cuts at f
    norm_num at f
    refine ⟨f.1,by linarith,?_⟩
    by_cases h : a < 1
    · exact .inl h
    right; linarith [f.2.2]
  rintro ⟨ha,hc,lt⟩ n m k hn hk b
  apply below hk hn
  have e : (m : ℝ) < n + (k : ℝ) := by
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have kp : (0 : ℝ) < k := by exact_mod_cast hk
    rcases lt with y | y <;> nlinarith
  exact_mod_cast e

theorem all_lengths :
    (∀ r : ℕ, 0 < r → region (Fin r) a c) ↔ a ≤ 1 ∧ c ≤ 1 ∧ (a < 1 ∨ c < 1) := by
  rw [← infinite (T := ℕ)]
  constructor
  · intro p n m k hn hk b
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    by_cases short : m < n
    · exact below hk hn (by omega)
    let A := Fin n → Set (Fin m)
    have z := p (Fintype.card A) Fintype.card_pos n m k hn hk b
    have g : guarantee (Fin n) (Fin m) A k := pull (Fintype.equivFin A).toEmbedding z
    exact (candidates (by simpa using le_of_not_gt short) g).gives
  intro p r hr
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  exact fun n m k hn hk b ↦ finite_pull (p n m k hn hk b)

/-- At an individual market with enough goods this asks for one
point even if all failed checks at once are prescribed. -/
theorem combined :
    plane (fun n m k ↦ n ≤ m → attainable (Fin n) (Fin m) k) a c ↔
      a ≤ 1 ∧ c ≤ 1 ∧ (a < 1 ∨ c < 1) := by
  rw [← infinite (T := ℕ)]
  constructor
  · intro p n m k hn hk b
    by_cases h : n ≤ m
    · exact (p n m k hn hk b h).gives
    exact below hk hn (by omega)
  intro p n m k hn hk b h
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact (infinite_iff (T := ℕ) (by simpa using h :
    Nat.card (Fin n) ≤ Nat.card (Fin m))).mp (p n m k hn hk b)

end FairMany.Affine
