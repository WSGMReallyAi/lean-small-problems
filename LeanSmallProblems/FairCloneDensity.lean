module

public import LeanSmallProblems.FairCloneUpper

/-! Resolution of the previous equality question, and a new test for
equality at the lower slope. -/
@[expose] public section
namespace FairMany
open Clone Filter

lemma clone_square (t : ℕ) : 2*(t^2+2)+5 ≤ 9*3^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ 3]
    have a : t ≤ t^2 := by cases t <;> nlinarith
    nlinarith

theorem density_clone {k : ℕ} (hk : 1 ≤ k) : density k ≤ 2*(k:ℝ) := by
  by_contra! bad
  let δ := density k - 2*(k:ℝ)
  have pos : 0 < δ := sub_pos.mpr bad
  obtain ⟨t,h⟩ := exists_nat_gt (5/δ)
  have tp : (0:ℝ) < t := (by positivity : (0:ℝ) < 5/δ).trans h
  rw [div_lt_iff₀ pos] at h
  have one : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from
    (by exact_mod_cast tp : 0 < t))
  have step := mul_lt_mul_of_pos_left h tp
  obtain ⟨m,b,c⟩ := layered hk t (by omega) (clone_square t)
  have hn : 2 ≤ t^2+2 := by omega
  have z := density_le (k := k) hn
  rw [le_div_iff₀ (by positivity)] at z
  have w : (firstBad (t^2+2) k : ℝ) ≤ 2*k*((t:ℝ)^2+2)+4+t := by
    exact_mod_cast Ordinary.first_le hn (b.failure c)
  push_cast at z
  unfold δ at pos step
  nlinarith

theorem density_reserve_strict {k : ℕ} (hk : 1 ≤ k) : density k < 2*(k:ℝ)+3/2 :=
  (density_clone hk).trans_lt (by linarith)

theorem density_clone_iff {k : ℕ} (hk : 1 ≤ k) :
    density k = 2*(k:ℝ) ↔ ∀ n : ℕ, 2 ≤ n → Universal n (2*k*n-1) k := by
  constructor
  · intro e n hn
    apply (density_iff.mp e.ge) n hn
    have l : 1 ≤ 2*k*n := by nlinarith
    rw [Nat.cast_sub l]; push_cast; linarith
  intro h
  apply le_antisymm (density_clone hk)
  apply density_iff.mpr
  intro n hn m hm
  have z : m < 2*k*n := by exact_mod_cast hm
  exact (universal_iff_lt hn).mpr (lt_of_le_of_lt (by omega : m ≤ 2*k*n-1)
    ((universal_iff_lt hn).mp (h n hn)))

theorem clone_alternatives {k : ℕ} (hk : 2 ≤ k) :
    (∀ n : ℕ, 4 ≤ n → 2*k*n ≤ firstBad n k ∧ firstBad n k ≤ 2*k*n+4) ∨
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (firstBad n k : ℝ) < (2*k-δ)*n) := by
  have u : 1 ≤ k := by omega
  rcases (density_clone u).eq_or_lt with e|lt
  · left
    intro n hn
    have h := (universal_iff_lt (by omega : 2 ≤ n)).mp
      ((density_clone_iff u).mp e n (by omega))
    exact ⟨by omega,clone_flat hn hk⟩
  right
  obtain ⟨c,l,r⟩ := exists_between lt
  refine ⟨2*k-c,sub_pos.mpr r,?_⟩
  filter_upwards [eventually_ge_atTop 2,above_density l] with n hn h
  obtain ⟨m,t,bad⟩ := h
  rw [sub_sub_cancel]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (failure_le bad)) t

end FairMany
