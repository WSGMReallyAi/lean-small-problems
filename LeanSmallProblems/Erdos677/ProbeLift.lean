module

public import LeanSmallProblems.Erdos677.HeightProbe

/-!
# 有限素数幂读数不能单独替代高度条件

固定左段，沿同一条等差数列平移右段。即使同时保留任意有限张素数精度表、
附加同余、全部格子及所有区域检验，右起点仍可任意高，最终必破坏高度条件。
-/

@[expose] public section
namespace Erdos677.HeightProbe
open Finset Period Packets Alignment.Sieve
open scoped Nat

variable {m m' n k Q : ℕ} {S : Finset (ℕ × ℕ)}

def step (m n k Q : ℕ) (S : Finset (ℕ × ℕ)) : ℕ :=
  Q.lcm ((prodI n k ^ 2).lcm (S.lcm (fun z ↦ z.1 ^ ((Y m n k).factorization z.1 + z.2))))

theorem step_pos (m n k : ℕ) (hQ : 0 < Q) (hs : ∀ z ∈ S, Nat.Prime z.1) :
    0 < step m n k Q S := by
  have hn : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  apply Nat.lcm_pos hQ
  apply Nat.lcm_pos (pow_pos hn _)
  exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun z hz ↦ (pow_pos (hs z hz).pos _).ne')

theorem same_common (h : m ≡ m' [MOD prodI n k ^ 2]) : common m n k = common m' n k := by
  have he : (grid k).lcm (cell m n) = (grid k).lcm (cell m' n) :=
    Finset.lcm_congr rfl (Shadow.cells h)
  rw [grid, MatrixLaw.rectangle m n Subset.rfl Subset.rfl,
    MatrixLaw.rectangle m' n Subset.rfl Subset.rfl] at he
  simpa only [common,MatrixLaw.full] using he

/-- 表中每个模数保持不变，因而保留全部真假值，包括原来未通过的检验。 -/
theorem unchanged (h : m ≡ m' [MOD step m n k Q S]) :
    m ≡ m' [MOD Q] ∧ m ≡ m' [MOD prodI n k ^ 2] ∧ loss m' k = loss m k ∧
      common m' n k = common m n k ∧
      ∀ z ∈ S, probe m' n k z.1 z.2 ↔ probe m n k z.1 z.2 := by
  unfold step at h
  have h₁ := h.of_dvd (Nat.dvd_lcm_right _ _)
  have h₂ := h₁.of_dvd (Nat.dvd_lcm_left _ _)
  have hl := (Shadow.low h₂).1.symm
  refine ⟨h.of_dvd (Nat.dvd_lcm_left _ _),h₂,hl,(same_common h₂).symm,?_⟩
  intro z hz
  have hv := (h₁.of_dvd (Nat.dvd_lcm_right _ _)).of_dvd (Finset.dvd_lcm hz)
  have hx := (Shadow.shifted hv k).mul_left (loss n k)
  have hy : Y m' n k = Y m n k := by rw [Y,Y,hl]
  rw [probe,probe,hy]
  exact ⟨fun hc ↦ hx.trans hc,fun hc ↦ hx.symm.trans hc⟩

/-- 起点参数越过固定门槛后，整条等差数列都违反弱高度界。 -/
theorem progression (m n : ℕ) (hk : 0 < k) (hQ : 0 < Q) (hs : ∀ z ∈ S, Nat.Prime z.1)
    {t : ℕ} (ht : n + k + (k - 1)! * common m n k ≤ t) :
    let m' := m + step m n k Q S * t
    t ≤ m' ∧ n + k ≤ m' ∧ m ≡ m' [MOD Q] ∧ m ≡ m' [MOD prodI n k ^ 2] ∧
      loss m' k = loss m k ∧ common m' n k = common m n k ∧
      (∀ z ∈ S, probe m' n k z.1 z.2 ↔ probe m n k z.1 z.2) ∧
      (k - 1)! * common m' n k < (m' + 1) ^ k ∧ lcmInterval m' k ≠ lcmInterval n k := by
  intro m'
  have hu : t ≤ m' :=
    (Nat.le_mul_of_pos_left t (step_pos m n k hQ hs)).trans (Nat.le_add_left _ _)
  have hm : n + k ≤ m' := by omega
  have h : m ≡ m' [MOD step m n k Q S] := by simp [m']
  obtain ⟨h₁,h₂,hl,hg,hp⟩ := unchanged h
  have hh : (k-1)! * common m' n k < (m'+1)^k := by
    rw [hg]
    exact lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' _)
  refine ⟨hu,hm,h₁,h₂,hl,hg,hp,hh,fun he ↦ ?_⟩
  exact hh.not_ge ((weak_iff hk hm Nat.prime_two).mp he).1

theorem lift (m n : ℕ) (hk : 0 < k) (hQ : 0 < Q) (hs : ∀ z ∈ S, Nat.Prime z.1) (N : ℕ) :
    ∃ m', N ≤ m' ∧ n + k ≤ m' ∧ m ≡ m' [MOD Q] ∧ m ≡ m' [MOD prodI n k ^ 2] ∧
      loss m' k = loss m k ∧ common m' n k = common m n k ∧
      (∀ z ∈ S, probe m' n k z.1 z.2 ↔ probe m n k z.1 z.2) ∧
      (k - 1)! * common m' n k < (m' + 1) ^ k ∧ lcmInterval m' k ≠ lcmInterval n k := by
  let b := n + k + (k - 1)! * common m n k
  have hu := progression m n hk hQ hs (show b ≤ b + N from Nat.le_add_right _ _)
  exact ⟨_,(Nat.le_add_left N b).trans hu.1,hu.2⟩

end Erdos677.HeightProbe
