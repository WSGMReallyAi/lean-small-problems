module

public import LeanSmallProblems.FairReserveUpper

/-! A uniform asymptotic improvement, and an exact reduction of
equality to a single supply per even population. -/
@[expose] public section
namespace FairMany
open Filter
variable {n k g : ℕ}

theorem reserve_savings (n k : ℕ) :
    labelSupply n k = reserveSupply n k + 2*k*(n/2)/(4*k+1) := by
  unfold labelSupply reserveSupply extraSupply; omega

theorem reserve_even_upper (k : ℕ) (hg : 0 < g) :
    firstBad (2*g) k ≤ g*(4*k+3)+1 := by
  have h := reserve_upper (k := k) (show 2 ≤ 2*g by omega)
  unfold reserveSupply at h
  rwa [show 2*g/2 = g by omega,show 2*g%2 = 0 by omega,zero_mul,add_zero] at h

theorem density_reserve (k : ℕ) : density k ≤ 2*(k : ℝ)+3/2 := by
  by_contra! bad
  let t := 2*density k - (4*k+3)
  have pos : 0 < t := by unfold t; linarith
  obtain ⟨a,h⟩ := exists_nat_gt (1/t)
  have z : (0:ℝ) < a := (by positivity : 0 < 1/t).trans h
  have ha : 0 < a := by exact_mod_cast z
  have b := density_le (k := k) (show 2 ≤ 2*a by omega)
  rw [le_div_iff₀ (by positivity)] at b
  have cap : (firstBad (2*a) k : ℝ) ≤ a*(4*(k:ℝ)+3) + 1 := by
    exact_mod_cast reserve_even_upper k ha
  rw [div_lt_iff₀ pos] at h
  unfold t at h
  push_cast at b
  linarith

theorem density_reserve_iff (k : ℕ) :
    density k = 2*(k:ℝ)+3/2 ↔ ∀ g : ℕ, 0 < g → Universal (2*g) (g*(4*k+3)-1) k := by
  constructor
  · intro e g hg
    apply (density_iff.mp e.ge) (2*g) (by omega)
    rw [Nat.cast_sub (by nlinarith : 1 ≤ g*(4*k+3))]
    push_cast
    linarith
  intro h
  apply le_antisymm (density_reserve k)
  apply density_iff.mpr
  intro n hn m hm
  by_contra no
  have c := failure_le (copies_fail (by omega) (show 1 ≤ 2 by omega) no)
  have u := (universal_iff_lt (by omega : 2 ≤ 2*n)).mp (h n (by omega))
  have lt : 2*m < n*(4*k+3) := by
    have r : 2*(m:ℝ) < n*(4*(k:ℝ)+3) := by linarith
    exact_mod_cast r
  omega

theorem reserve_alternatives (k : ℕ) :
    (∀ g : ℕ, 0 < g → firstBad (2*g) k = g*(4*k+3) ∨ firstBad (2*g) k = g*(4*k+3)+1) ∨
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (firstBad n k : ℝ) < (2*k+3/2-δ)*n) := by
  rcases (density_reserve k).eq_or_lt with e|lt
  · left
    intro g hg
    have u := (universal_iff_lt (by omega : 2 ≤ 2*g)).mp
      ((density_reserve_iff k).mp e g hg)
    have b := reserve_even_upper k hg
    omega
  right
  obtain ⟨c,u,v⟩ := exists_between lt
  refine ⟨2*k+3/2-c,sub_pos.mpr v,?_⟩
  filter_upwards [eventually_ge_atTop 2,above_density u] with n hn h
  obtain ⟨m,t,bad⟩ := h
  rw [sub_sub_cancel]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (failure_le bad)) t

end FairMany
