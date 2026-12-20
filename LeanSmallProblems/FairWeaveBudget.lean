module

public import LeanSmallProblems.FairWeavePeople
import Mathlib.Tactic.Linarith

/-! An exact finite reduction at a fixed budget, including arbitrary
infinite index sets. Critical points are retained inside the window. -/
@[expose] public section
namespace FairMany.Affine
open Atlas.Joint
variable {T : Type*} {a c : ℝ} {n k d L : ℕ}

def windowTests (T : Type*) (L k : ℕ) (a c : ℝ) :=
  a ≤ 1 ∧ ∀ n d : ℕ, 2 ≤ n → n ≤ L → d ≤ 3 * k + 2 →
    ¬ tests T n (n + k + d) k → a * n + c * k < n + (k : ℝ) + d

lemma pair_cap (e : Bool ↪ T) (hk : 0 < k) (hn : 2 ≤ n) :
    ¬ tests T n (n + k + (3 * k + 2)) k := by
  intro g
  have z := (two_iff (I := Fin n) (G := Fin (n + k + (3 * k + 2)))
    (by simpa using hn) (q := 4 * k + 2) (by simp; omega) hk).mp (pull e g)
  omega

theorem window_tests [Nonempty T] (e : Bool ↪ T) (hk : 0 < k) (hl : 2 ≤ L)
    (tail : ∀ n d : ℕ, L ≤ n → tests T L (L + k + d) k → tests T n (n + k + d) k) :
    byBudget T k a c ↔ windowTests T L k a c := by
  constructor
  · intro p
    have all (n d : ℕ) (hn : 2 ≤ n) (fail : ¬ tests T n (n + k + d) k) :
        a * n + c * k < n + (k : ℝ) + d := by
      by_contra! b
      exact fail (p _ _ (by omega) (by push_cast; linarith))
    have u : a - 1 ≤ 0 := by
      apply per_unit (y := 4 * (k : ℝ) + 4 - c * k - 2 * a)
      intro t ht
      have f := all (t + 2) _ (by omega) (pair_cap e hk (by omega))
      push_cast at f
      linarith
    exact ⟨by linarith,fun n d h _ _ ↦ all n d h⟩
  rintro ⟨ha,w⟩ n m hn b
  by_cases small : m < n + k
  · exact below hk hn small
  by_cases one : n = 1
  · subst n
    intro u v X x l j O f
    obtain ⟨t⟩ := ‹Nonempty T›
    apply False.elim
    apply f t
    refine ⟨∅,by simp,by simp,fun i _ ↦ ?_⟩
    rw [Subsingleton.elim i (j t)]
    exact (v _).monotone Set.sdiff_subset
  let d := m - (n + k)
  have eq : m = n + k + d := by unfold d; omega
  rw [eq] at b ⊢
  push_cast at b
  have low (r : ℕ) (hr : 2 ≤ r) (le : r ≤ L) (rn : r ≤ n) : tests T r (r + k + d) k := by
    have v : r + (k : ℝ) + d ≤ a * r + c * k := by
      nlinarith [Nat.cast_le (α := ℝ) |>.mpr rn]
    have top := w r _ hr le le_rfl (pair_cap e hk hr)
    push_cast at top
    have bound : d ≤ 3 * k + 2 := by
      have : (d : ℝ) ≤ ((3 * k + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact by_contradiction fun no ↦ (w r d hr le bound no).not_ge v
  rcases le_total n L with h|h
  · exact low _ (by omega) h le_rfl
  exact tail n d h (low _ hl le_rfl h)

theorem fixed_budget [Fintype T] (hr : 3 ≤ Fintype.card T) (hk : 0 < k) :
    byBudget T k a c ↔ windowTests T (min (Fintype.card T) (k + 3)) k a c := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool ≤ Fintype.card T by simp; omega)
  apply window_tests e hk (by omega)
  intro n d h
  let L := min (Fintype.card T) (k + 3)
  have step (r : ℕ) (p : L ≤ r) :
      tests T r (r + k + d) k ↔ min r (Fintype.card T) ≤ 2 + k / (d + 1) := by
    have u := Nat.div_le_self k (d + 1)
    unfold L at p
    unfold tests
    simpa only [Nat.card_fin] using
      (finite_phase (I := Fin r) (G := Fin (r + k + d)) (k := k) (d := d)
        (by simp; omega) hr (by simp) (by simp only [Nat.card_fin]; intro; left; omega))
  have u := Nat.div_le_self k (d + 1)
  rw [step _ le_rfl,step _ h]
  omega

theorem fixed_infinite [Infinite T] (hk : 0 < k) :
    byBudget T k a c ↔ windowTests T (k + 3) k a c := by
  let e : Bool ↪ T := (Fintype.equivFin Bool).toEmbedding.trans
    (⟨fun i ↦ Infinite.natEmbedding T i.val,
      fun _ _ f ↦ Fin.ext ((Infinite.natEmbedding T).injective f)⟩)
  apply window_tests e hk (by omega)
  intro n d h p
  have u := Nat.div_le_self k (d + 1)
  have b := (infinite_phase (I := Fin (k + 3)) (G := Fin (k + 3 + k + d))
    (k := k) (d := d) (by simp) (by simp) (.inl (by rw [Nat.card_fin]; omega))).mp p
  rw [Nat.card_fin] at b
  omega

end FairMany.Affine
