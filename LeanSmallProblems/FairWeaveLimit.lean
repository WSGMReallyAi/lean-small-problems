module

public import LeanSmallProblems.FairWeaveWeak
import Mathlib.Tactic.Linarith

/-! A lower bound on first failure, and an all-budget endpoint test.
For rational population weight any lowering can be required to use
a budget beyond an arbitrary finite cutoff. -/
@[expose] public section
namespace FairMany.Affine
open Set
variable {a : ℝ} {n k : ℕ}

theorem first_bound (hn : 3 ≤ n) (hk : 0 < k) :
    n + k + (2 * k + n - 4) / (2 * n - 3) < firstBad n k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  apply (universal_iff_lt (by omega : 2 ≤ n)).mp
  apply (uniform_cover_iff k).mpr
  intro u v
  apply Weave.range v (by simpa using hn) hk (d := (2 * k + n - 4) / (2 * n - 3))
    (by simp)
  rw [Nat.card_fin,Nat.mul_comm (2 * n - 3)]
  have := Nat.div_mul_le_self (2 * k + n - 4) (2 * n - 3)
  omega

theorem descent (safe : fair a 0) :
    fair a (budgetLimit a) ↔ ∀ n k, 2 ≤ n → 0 < k →
      ∃ i l, 2 ≤ i ∧ 0 < l ∧ rate l a i < rate k a n := by
  have bd : BddBelow (prices num bud a) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,l,hi,hl,rfl⟩
    have h := fair_iff.mp safe i l hi hl
    simp only [zero_mul,add_zero] at h
    exact div_nonneg (sub_nonneg.mpr h.le) (Nat.cast_nonneg _)
  rw [fair_iff]
  constructor
  · intro p n k hn hk
    by_contra! no
    have lo : rate k a n ≤ budgetLimit a := by
      apply le_csInf (inhabited_prices _ _ _)
      rintro _ ⟨i,l,hi,hl,rfl⟩
      exact no i l hi hl
    have h := (div_le_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk)).mp lo
    linarith [p n k hn hk]
  intro p n k hn hk
  obtain ⟨i,l,hi,hl,lt⟩ := p n k hn hk
  have w : budgetLimit a ≤ rate l a i := csInf_le bd ⟨i,l,hi,hl,rfl⟩
  have q := (lt_div_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk)).mp (w.trans_lt lt)
  linarith

theorem escape_budget (safe : fair a 0)
    (localMin : ∀ l : ℕ, 0 < l → ∃ i, 2 ≤ i ∧ ∀ c, slice l a c ↔ c < rate l a i) :
    fair a (budgetLimit a) ↔ ∀ n k B, 2 ≤ n → 0 < k →
      ∃ i l, 2 ≤ i ∧ B < l ∧ rate l a i < rate k a n := by
  rw [descent safe]
  refine ⟨fun p n k B hn hk ↦ ?_,fun h n k hn hk ↦ h n k 0 hn hk⟩
  induction B generalizing n k with
  | zero => exact p n k hn hk
  | succ b ih =>
    obtain ⟨i,hi,opt⟩ := localMin (b+1) (by omega)
    have step (j) (hj : 2 ≤ j) : rate (b+1) a i ≤ rate (b+1) a j := by
      by_contra! h
      have e := slice_iff.mp ((opt _).mpr h) j hj
      unfold rate at e
      rw [div_mul_cancel₀ _ (by positivity)] at e
      linarith
    obtain ⟨x,r,hx,hr,w⟩ := ih n k hn hk
    by_cases eq : r = b+1
    · subst r
      obtain ⟨y,s,hy,hs,z⟩ := ih i (b+1) hi (by omega)
      have ne : s ≠ b+1 := by
        intro h
        subst s
        exact z.not_ge (step y hy)
      exact ⟨y,s,hy,by omega,z.trans_le ((step x hx).trans w.le)⟩
    exact ⟨x,r,hx,by omega,w⟩

theorem rational_endpoint (p q : ℕ) (hq : 0 < q) (safe : fair ((p : ℝ) / q) 0) :
    fair ((p : ℝ) / q) (budgetLimit ((p : ℝ) / q)) ↔ ∀ n k B, 2 ≤ n → 0 < k →
      ∃ i l, 2 ≤ i ∧ B < l ∧ rate l ((p : ℝ) / q) i < rate k ((p : ℝ) / q) n :=
  escape_budget safe fun l hl ↦ rational_window hl p q hq (joint_slices.mp safe l hl)

theorem unit_endpoint :
    fair 1 (budgetLimit 1) ↔ ∀ n k B, 2 ≤ n → 0 < k →
      ∃ i l, 2 ≤ i ∧ B < l ∧ rate l 1 i < rate k 1 n :=
  escape_budget (base le_rfl (by norm_num)) fun _ ↦ original_window

end FairMany.Affine
