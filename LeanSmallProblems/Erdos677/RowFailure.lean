module

public import LeanSmallProblems.Erdos677.Central
public import LeanSmallProblems.Erdos677.Failure
public import LeanSmallProblems.Erdos677.OneRow

/-!
# Erdős 677 单行必有失败格子的充分条件

从中心行任意两格的联合上界出发，排除因子集中的情形。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout Period

/-- 单行的逆否方向，明确给出一个未通过的列号。 -/
theorem missed {m n k i : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hi : i ∈ Ioc 0 k)
    (hu : (Nat.lcmUpto k) ^ 3 ≤ m + i) (hl : large m n k) (hab : coef n m k < coef m n k)
    (hne : lcmInterval m k ≠ lcmInterval n k) :
    ∃ j ∈ Ioc 0 k, ¬ passes m n k i j := by
  by_contra! h
  apply hne
  refine (single hk hm hi hu).mpr ⟨hl,hab,?_⟩
  rintro ⟨a,j⟩ hz
  obtain ⟨hz,ha⟩ := mem_filter.mp hz
  change a = i at ha
  subst a
  exact h j (mem_product.mp hz).2

/-- 任意两格的联合限制。 -/
theorem pair_bound {m n k i j l : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hi : k = i + i + 1) (hj : j ∈ Ioc 0 k) (hl : l ∈ Ioc 0 k) (hjl : j ≠ l)
    (he : lcmInterval m k = lcmInterval n k) :
    (packet m n k (i + 1, j) * packet m n k (i + 1, l)) ^ 6 ≤
      50 * (Nat.lcmUpto k) ^ 23 * (m + (i + 1)) ^ 5 := by
  have hrow : i + 1 ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
  have hc := coprime m n (le_refl k) (z := (i + 1, j)) (w := (i + 1, l))
    (mem_product.mpr ⟨hrow,hj⟩)
    (mem_product.mpr ⟨hrow,hl⟩) (by simp [hjl])
  obtain ⟨ux,uy⟩ := Nat.dvd_gcd_iff.mp (packet_dvd m n k (i + 1, j))
  obtain ⟨vx,vz⟩ := Nat.dvd_gcd_iff.mp (packet_dvd m n k (i + 1, l))
  have hj' := mem_Ioc.mp hj
  have hl' := mem_Ioc.mp hl
  exact Central.pair hk hm hi (by omega) he
    (mem_Ioc.mpr (by dsimp; omega)) (mem_Ioc.mpr (by dsimp; omega)) ux uy vx vz hc

/-- 只给定中心数的素因子种数，不要求知道它们在左段的位置。 -/
theorem sparse_miss {m n k i : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hi : k = i + i + 1) (hl : large m n k) (hab : coef n m k < coef m n k)
    (ht : 50 * (Nat.lcmUpto k) ^ 23 < m + (i + 1))
    (hs : (m + (i + 1)).primeFactors.card ≤ 2) :
    ∃ j ∈ Ioc 0 k, ¬ passes m n k (i + 1) j := by
  have h := Nat.pow_le_pow_right (Nat.lcmUpto_pos k) (show 3 ≤ 23 by decide)
  refine missed (by omega) hm (mem_Ioc.mpr (by omega)) (by omega) hl hab ?_
  exact fun he ↦ ht.not_ge (Central.sparse hk hm hi (by omega) he hs)

/-- 两格的乘积足够大就可排除相等，其余格无需取一。 -/
theorem pair_miss {m n k i j l : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hi : k = i + i + 1) (hj : j ∈ Ioc 0 k) (hl : l ∈ Ioc 0 k) (hjl : j ≠ l)
    (hg : large m n k) (hab : coef n m k < coef m n k)
    (ht : (Nat.lcmUpto k) ^ 3 ≤ m + (i + 1))
    (hp : 50 * (Nat.lcmUpto k) ^ 23 * (m + (i + 1)) ^ 5 <
      (packet m n k (i + 1, j) * packet m n k (i + 1, l)) ^ 6) :
    ∃ a ∈ Ioc 0 k, ¬ passes m n k (i + 1) a :=
  missed (by omega) hm (mem_Ioc.mpr (by omega)) ht hg hab
    fun he ↦ hp.not_ge (pair_bound hk hm hi hj hl hjl he)

/-- 如果除指定两列以外所有模数都为一，则直接定位到这两列之一。 -/
theorem two_miss {m n k i j l : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hi : k = i + i + 1) (hj : j ∈ Ioc 0 k) (hl : l ∈ Ioc 0 k) (hjl : j ≠ l)
    (hg : large m n k) (hab : coef n m k < coef m n k)
    (ht : 50 * (Nat.lcmUpto k) ^ 29 < m + (i + 1))
    (hs : ∀ a ∈ Ioc 0 k, a ≠ j → a ≠ l → packet m n k (i + 1, a) = 1) :
    ¬ passes m n k (i + 1) j ∨ ¬ passes m n k (i + 1) l := by
  let x := m + (i + 1)
  let L := Nat.lcmUpto k
  let P := packet m n k (i + 1, j) * packet m n k (i + 1, l)
  have hp : 0 < x := by unfold x; omega
  have hrow : i + 1 ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
  have h : (Nat.lcmUpto k) ^ 3 ≤ x := by
    have := Nat.pow_le_pow_right (Nat.lcmUpto_pos k) (show 3 ≤ 29 by decide)
    unfold x; omega
  have hn : lcmInterval m k ≠ lcmInterval n k := by
    intro he
    have sub : {(i + 1, j),(i + 1, l)} ⊆ row k (i + 1) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hrow,hj⟩,rfl⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hrow,hl⟩,rfl⟩
    have eq : P = outside x k := by
      rw [← row_mass hrow he.dvd]
      unfold Overlap.mass
      rw [← prod_subset sub,prod_pair (by simp [hjl])]
      rintro ⟨a,b⟩ hz hn
      obtain ⟨hz,ha⟩ := mem_filter.mp hz
      change a = i + 1 at ha
      subst a
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, true_and, not_or,
        eq_self] at hn
      exact hs b (mem_product.mp hz).2 hn.1 hn.2
    have hx : x ≤ P * L := by
      rw [eq]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left x L)).symm.le.trans
        (Nat.mul_le_mul_left _ (Nat.gcd_le_right x (Nat.lcmUpto_pos k)))
    apply ht.not_ge
    change x ≤ 50 * L ^ 29
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 5)
    calc
      x * x ^ 5 = x ^ 6 := by ring
      _ ≤ (P * L) ^ 6 := Nat.pow_le_pow_left hx _
      _ = P ^ 6 * L ^ 6 := mul_pow _ _ _
      _ ≤ 50 * L ^ 23 * x ^ 5 * L ^ 6 :=
        Nat.mul_le_mul_right _ (pair_bound hk hm hi hj hl hjl he)
      _ = _ := by ring
  obtain ⟨a,ha,hf⟩ := missed (by omega) hm hrow h hg hab hn
  by_cases h₁ : a = j
  · exact Or.inl (h₁ ▸ hf)
  by_cases h₂ : a = l
  · exact Or.inr (h₂ ▸ hf)
  exfalso
  apply hf
  unfold passes
  rw [hs a ha h₁ h₂,Nat.cast_one]
  exact Int.modEq_one

end Erdos677.Signal
