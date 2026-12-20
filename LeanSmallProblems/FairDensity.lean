module

public import LeanSmallProblems.FairThreshold
public import Mathlib.Analysis.Subadditive

/-! A sharp per-capita guarantee for each fixed budget. The limit concerns
finite markets of growing size, with no assumption of monotonicity in n. -/
@[expose] public section
namespace FairMany
open Set Filter Topology

variable {n k l : ℕ} {c : ℝ}

namespace Density

/-- Auxiliary terms at 0 and 1 only serve to extend subadditivity to ℕ. -/
noncomputable def cost (k n : ℕ) := if 2 ≤ n then firstBad n k else 3*k+2

lemma cost_large (hn : 2 ≤ n) : cost k n = firstBad n k := ite_eq_left hn

lemma step (n : ℕ) : cost k (n+1) ≤ cost k n + (3*k+2) := by
  by_cases b : 2 ≤ n
  · rw [cost_large (by omega),cost_large b]
    have := firstBad_succ (k := k) b
    omega
  have two : firstBad 2 k ≤ 4*k+4 := by
    apply failure_le
    rw [universal_two]
    split <;> omega
  by_cases h : n = 0
  · subst n; simp [cost]
  rw [show n = 1 by omega]
  simp [cost]
  omega

lemma add (a b : ℕ) : cost k (a+b) ≤ cost k a + cost k b := by
  have small (i j : ℕ) (h : ¬ 2 ≤ j) : cost k (i+j) ≤ cost k i + cost k j := by
    by_cases z : j = 0
    · simp [z]
    rw [show j = 1 by omega]
    exact step i
  by_cases ha : 2 ≤ a
  · by_cases hb : 2 ≤ b
    · rw [cost_large (by omega),cost_large ha,cost_large hb]
      exact firstBad_add ha hb
    exact small a b hb
  rw [Nat.add_comm a b, Nat.add_comm (cost k a)]
  exact small b a ha

lemma sub (k : ℕ) : Subadditive (fun n ↦ (cost k n : ℝ)) := by
  intro i j
  dsimp only
  exact_mod_cast add (k := k) i j

lemma bounded (k : ℕ) : BddBelow (range fun n : ℕ ↦ (cost k n : ℝ) / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  positivity

end Density

/-- Optimal constant for strict supply ceilings m < c·n over all n ≥ 2. -/
noncomputable def density (k : ℕ) := (Density.sub k).lim

theorem tendsto_density (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (firstBad n k : ℝ) / n) atTop (𝓝 (density k)) := by
  apply ((Density.sub k).tendsto_lim (Density.bounded k)).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Density.cost_large hn]

theorem density_le (hn : 2 ≤ n) : density k ≤ (firstBad n k : ℝ) / n := by
  simpa only [density,Density.cost_large hn] using
    (Density.sub k).lim_le_div (Density.bounded k) (n := n) (by omega)

theorem density_glb (k : ℕ) :
    IsGLB ((fun n : ℕ ↦ (firstBad n k : ℝ) / n) '' Ici 2) (density k) := by
  constructor
  · rintro _ ⟨n,b,rfl⟩
    exact density_le b
  intro c h
  apply ge_of_tendsto (tendsto_density k)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact h ⟨n,hn,rfl⟩

theorem density_mono (h : k ≤ l) : density k ≤ density l := by
  apply (density_glb l).2
  rintro _ ⟨n,b,rfl⟩
  apply (density_le b).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (firstBad_mono b h)) (Nat.cast_nonneg n)

theorem density_bounds (hk : 0 < k) : 1 ≤ density k ∧ density k ≤ 2*(k : ℝ)+2 := by
  constructor
  · apply (density_glb k).2
    rintro _ ⟨n,b,rfl⟩
    change 2 ≤ n at b
    have low := (universal_iff_lt b).mp (small_surplus (by omega) hk le_rfl)
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n),one_mul]
    exact_mod_cast (show n ≤ firstBad n k by omega)
  have h := density_le (k := k) (n := 2) le_rfl
  rw [firstBad_two hk] at h
  push_cast at h
  linarith

/-- Above the limiting ratio, every sufficiently large population has
a failure strictly below the proposed ceiling. -/
theorem above_density (hc : density k < c) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) < c*n ∧ ¬ Universal n m k := by
  filter_upwards [eventually_ge_atTop 2,(tendsto_density k).eventually (gt_mem_nhds hc)]
    with n hn small
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨_,(div_lt_iff₀ pos).mp small,firstBad_fails hn⟩

theorem density_iff :
    c ≤ density k ↔ ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, (m : ℝ) < c*n → Universal n m k := by
  constructor
  · intro h n hn m hm
    have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have upper := (le_div_iff₀ pos).mp (h.trans (density_le hn))
    exact (universal_iff_lt hn).mpr (Nat.cast_lt.mp (hm.trans_le upper))
  intro h
  apply (density_glb k).2
  rintro _ ⟨n,b,rfl⟩
  change 2 ≤ n at b
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact le_of_not_gt fun bad ↦ firstBad_fails b (h n b _ ((div_lt_iff₀ pos).mp bad))

end FairMany
