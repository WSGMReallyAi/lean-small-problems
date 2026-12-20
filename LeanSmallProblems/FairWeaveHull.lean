module

public import LeanSmallProblems.FairWeaveRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two finite contacts and one slope, including the third criterion. -/
@[expose] public section
namespace FairMany.Weave
open Affine
variable {s d k : ℕ} {x y a c : ℝ}

def turn (s : ℕ) := 2 * s ^ 2 + s + 7
def corner (s : ℕ) := 2 * s ^ 2 * (s + 1) + 7 * s + 4

lemma identity (s : ℕ) : Hull.Contact s s (turn s) (corner s) := by
  unfold Hull.Contact turn corner
  exact ⟨by ring,by ring,by nlinarith⟩

abbrev cuts (s : ℕ) := Hull.envelope s (turn s) (corner s)

theorem cuts_iff (hs : 1 ≤ s) :
    cuts s x y ↔ ∀ d k : ℕ, 0 < k → (d : ℝ) ≤ x + y * k → Hull.accept s s d k :=
  Hull.envelope_iff (identity s) le_rfl hs

theorem guarantee (hs : 1 ≤ s) (p : cuts s ((a - 1) * (s + 2 : ℝ)) (c - 1))
    {m : ℕ} (hk : 0 < k) (b : (m : ℝ) ≤ a * (s + 2 : ℝ) + c * k) :
    Universal (s + 2) m k := by
  by_cases low : m ≤ s + 2 + k + 1
  · exact small_surplus (by omega) hk low
  let d := m - (s + 2 + k)
  have e : m = s + 2 + k + d := by unfold d; omega
  have r := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at r
  have z := (cuts_iff hs).mp p d k hk (by linarith)
  apply (uniform_cover_iff k).mpr
  intro u v
  rcases z with ⟨le,h⟩ | h
  · exact peak_surplus v hk le (by simpa using h) (by simp; omega)
  exact range v (by simp; omega) hk (d := d) (by simp; omega)
    (by rw [Nat.card_fin,show 2 * (s + 2) - 3 = 2 * s + 1 by omega]; omega)

/-- With unit population weight the limiting slope is included from
four people onwards. At three people it is a finite contact. -/
theorem endpoint (hs : 1 ≤ s) :
    cuts s 0 y ↔ y * (2 * (s : ℝ) + 1) ≤ 2 ∧ (s = 1 → y * 3 < 2) := by
  constructor
  · intro p
    refine ⟨p.2.2,fun h ↦ ?_⟩
    subst s
    have r := p.2.1
    norm_num [turn,corner] at r
    linarith
  rintro ⟨h,w⟩
  have one : (1 : ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨by nlinarith,?_,h⟩
  by_cases e : s = 1
  · subst s
    norm_num [turn,corner]
    linarith [w rfl]
  have two : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
  have idn := congrArg (Nat.cast : ℕ → ℝ) (identity s).1
  push_cast at idn
  apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ 2 * s + 1)
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (corner s))]

theorem unit_supply (hs : 1 ≤ s) (hk : 0 < k)
    (cap : (c - 1) * (2 * (s : ℝ) + 1) ≤ 2) (edge : s = 1 → (c - 1) * 3 < 2)
    {m : ℕ} (b : (m : ℝ) ≤ s + 2 + c * k) : Universal (s + 2) m k :=
  guarantee (a := 1) (c := c) hs (by simpa using (endpoint hs).mpr ⟨cap,edge⟩)
    hk (by simpa using b)

end FairMany.Weave
