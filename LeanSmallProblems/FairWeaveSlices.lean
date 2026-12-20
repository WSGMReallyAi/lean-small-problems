module

public import LeanSmallProblems.FairWeaveRows
import Mathlib.Tactic.Linarith

/-! Boundary arities and the low-slope fixed-population region. -/
@[expose] public section
namespace FairMany.Affine
open Atlas.Joint
variable {T : Type*} {a c : ℝ} {n m k : ℕ}

lemma two_at [Fintype T] (h : Fintype.card T = 2) (hn : 2 ≤ n) (hk : 0 < k) :
    tests T n m k ↔ m < n + 4 * k + 2 := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  by_cases s : m < n + k
  · exact iff_of_true (below hk (by omega) s) (by omega)
  let d := m - (n + k)
  have eq : m = n + k + d := by unfold d; omega
  unfold tests
  rw [two_tests h (by simpa using hn) (d := d) (by simp; omega) hk]
  omega

theorem two_people_slice [Fintype T] (h : Fintype.card T = 2) (hn : 2 ≤ n) :
    byPeople T n a c ↔ c ≤ 4 ∧ (a - 1) * n + c < 6 := by
  constructor
  · intro g
    have each (k : ℕ) (hk : 0 < k) : (a - 1) * n + (c - 4) * k < 2 := by
      by_contra! z
      exact (lt_irrefl _) ((two_at h hn hk).mp (g (n + 4 * k + 2) _ hk (by push_cast; linarith)))
    have slope : c - 4 ≤ 0 := by
      apply per_unit (y := 2 - (a - 1) * n)
      intro k hk
      linarith [each _ hk]
    have e := each 1 (by omega)
    push_cast at e
    exact ⟨by linarith,by linarith⟩
  rintro ⟨v,f⟩ m k hk b
  apply (two_at h hn hk).mpr
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have q : (m : ℝ) < n + 4 * (k : ℝ) + 2 := by nlinarith
  exact_mod_cast q

theorem two_budget_slice [Fintype T] (h : Fintype.card T = 2) (hk : 0 < k) :
    byBudget T k a c ↔ a ≤ 1 ∧ 2 * a + c * k < 4 * (k : ℝ) + 4 := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card Bool ≤
    Fintype.card T by simp [h])
  rw [window_tests e hk (L := 2) le_rfl (by
    intro n d hn
    rw [two_at h le_rfl hk,two_at h hn hk]
    omega)]
  constructor
  · rintro ⟨x,w⟩
    have b := w 2 _ le_rfl le_rfl le_rfl (pair_cap e hk le_rfl)
    push_cast at b
    exact ⟨x,by linarith⟩
  rintro ⟨x,b⟩
  refine ⟨x,?_⟩
  intro n d hn le hd no
  rw [two_at h hn hk] at no
  rw [show n = 2 by omega,show d = 3 * k + 2 by omega]
  push_cast
  linarith

theorem low_slope [Nonempty T] (e : Fin 4 ↪ T) (hn : 4 ≤ n) (hc : c ≤ 1) :
    byPeople T n a c ↔ (a - 1) * n + c < 1 := by
  constructor
  · intro p
    by_contra! b
    have f : tests (Fin 4) n (n + 1) 1 :=
      pull e (p _ _ (by omega) (by push_cast; linarith))
    have g := (arity (I := Fin n) (G := Fin (n + 1)) (T := Fin 4) (k := 1)
      (by simp; omega) (by simp) (by simp)).mp f
    simp only [Nat.card_fin,Fintype.card_fin] at g
    omega
  intro h m k hk b
  apply below hk (by omega)
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have q : (m : ℝ) < n + (k : ℝ) := by nlinarith
  exact_mod_cast q

end FairMany.Affine
