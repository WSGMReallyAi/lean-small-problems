module

public import LeanSmallProblems.TopKVoting.Pack

/-! # A limit of the separate scalar tests at budget 4/3

These are points of a relaxation. No realization by actual ballots is asserted.
-/

@[expose] public section
noncomputable section
namespace TopKVoting.Pack

/-- Unit winning radius, d = 0 and L = 4/3 in the accounting inequalities. -/
def Relax (t h p B A U D Z : ℝ) :=
  1 / 2 < t ∧ t ≤ 1 ∧ 0 ≤ h ∧ h ≤ t ∧ 0 ≤ A ∧ A ≤ 1 ∧
  0 ≤ U ∧ U ≤ 1 - t ∧ 0 ≤ D ∧ Z ≤ 1 ∧ 4 / 3 * D < Z ∧
  1 + U ≤ D + Z ∧ Z - D ≤ B ∧ Z - D ≤ B * A + p * U ∧
  A * t + (1 - A) * h ≤ 1 - Z ∧ 1 - t - h ≤ B ∧
  Z ≤ (1 - t) * A + t * (1 - A) + (1 + p) * U

/-- Either the least protected level admits a scalar failure, or the
highest level does, even with a partner of mass q above the crossing floor. -/
theorem scalar_limit (δ : ℝ) (lo : 0 ≤ δ) :
    (∃ t h U D Z, h ≤ 1 / 6 ∧ Relax t h (1 / 2 + δ)
      ((1 / 2 + δ) * (1 - t)) 0 U D Z) ∨
    (∃ t h q U D Z, 1 / 2 < t ∧ t < 7 / 13 ∧ 7 / 39 < h ∧
      4 / 3 - 7 / 3 * t < q ∧ q < 1 / 6 ∧
      Relax t h (1 / 2) ((1 - t) / 2 - δ * q) (1 / 2) U D Z) := by
  rcases le_or_gt (3 / 26) δ with hd|hd
  · left
    refine ⟨3 / 5,2 / 13,2 / 5,3 / 5,11 / 13,?_⟩
    unfold Relax
    refine ⟨by norm_num,?_⟩
    repeat' apply And.intro
    all_goals linarith
  right
  let ε := (3 / 26 - δ) / 20
  let t := 1 / 2 + ε
  let q := 1 / 6 - 2 * ε
  let B := (1 - t) / 2 - δ * q
  have he : 0 < ε := by unfold ε; linarith
  have ht : t < 0.506 := by unfold t ε; linarith
  have hq : 0 < q := by unfold q ε; linarith
  have hb : 3 / 13 < B := by
    have hx : 0 ≤ δ * ε := mul_nonneg lo he.le
    unfold B t q
    linarith only [hx,he,show 20 * ε = 3 / 26 - δ by unfold ε; ring]
  have hl : 1 / 2 < t := by unfold t; linarith
  have hm : B ≤ 1 / 4 := by unfold B; linarith [mul_nonneg lo hq.le]
  refine ⟨t,1-t-B,q,B/3,(3-B)/6,(1+B)/2,hl,by linarith,by linarith,
    by unfold q t; linarith,by unfold q; linarith,?_⟩
  change Relax t (1-t-B) (1/2) B _ _ _ _
  unfold Relax
  repeat' apply And.intro
  all_goals linarith

end TopKVoting.Pack
