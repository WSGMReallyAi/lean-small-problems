module

public import LeanSmallProblems.FairLabelUpper
public import LeanSmallProblems.FairDensity

/-! Savings over the four-agent construction and the limiting bound. -/
@[expose] public section
namespace FairMany
variable {n k g : ℕ}

lemma extraSupply_half (hg : 0 < g) : extraSupply g k + g/2 ≤ g := by
  have a := extraSupply_le g k
  by_contra! h
  have b := Nat.mul_le_mul_left (4*k+1) (show g+2 ≤ 2 * extraSupply g k by omega)
  linarith

theorem label_savings (k : ℕ) (hn : 2 ≤ n) :
    labelSupply n k + n/4 ≤ badSupply n k := by
  have h := extraSupply_half (k := k) (show 0 < n/2 by omega)
  unfold labelSupply badSupply
  rw [show 4*k+4 = 4*k+3+1 by omega,Nat.mul_add (n/2) (4*k+3),mul_one]
  omega

lemma label_rate (hk : 0 < k) (hg : 0 < g) :
    ((2*density k - (4*(k:ℝ)+3))*(4*k+1)-2*k)*g ≤ 4*k+1 := by
  have h := density_le (k := k) (show 2 ≤ 2*g by omega)
  rw [le_div_iff₀ (by positivity)] at h
  have u := label_upper hk (show 2 ≤ 2*g by omega)
  unfold labelSupply at u
  rw [show 2*g/2 = g by omega,show 2*g%2 = 0 by omega,zero_mul,add_zero] at u
  have b : (firstBad (2*g) k : ℝ) ≤ g*(4*(k:ℝ)+3) + extraSupply g k := by exact_mod_cast u
  have cap : (4*(k:ℝ)+1)*extraSupply g k ≤ 2*k*g + (4*k+1) := by
    exact_mod_cast extraSupply_le g k
  push_cast at h
  have t := mul_le_mul_of_nonneg_left (h.trans b) (by positivity : 0 ≤ 4*(k:ℝ)+1)
  linarith only [t, cap]

theorem density_labels (hk : 0 < k) :
    density k ≤ 2*(k:ℝ)+3/2+(k:ℝ)/(4*k+1) := by
  by_contra! bad
  let c := (2*density k - (4*(k:ℝ)+3))*(4*k+1)-2*k
  have pos : 0 < c := by
    have l : (k:ℝ)/(4*k+1) < density k - (2*k+3/2) := by linarith
    rw [div_lt_iff₀ (by positivity)] at l
    unfold c
    linarith
  obtain ⟨g,h⟩ := exists_nat_gt ((4*(k:ℝ)+1)/c)
  have h₀ : (0:ℝ) < g := lt_trans (by positivity) h
  have hg : 0 < g := by exact_mod_cast h₀
  exact (label_rate hk hg).not_gt (by
    change _ < c * (g:ℝ)
    rw [mul_comm c]
    exact (div_lt_iff₀ pos).mp h)

theorem density_improves (hk : 0 < k) : density k < 2*(k:ℝ)+7/4 := by
  have l : (k:ℝ)/(4*k+1) < 1/4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith [density_labels hk]

end FairMany
