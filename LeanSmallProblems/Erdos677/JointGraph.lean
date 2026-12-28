module

public import LeanSmallProblems.Erdos677.JointPartition

/-!
# 大素数图的独立性

每条边只需一个大于 k 的素数在两个端点的指数相同且为正。
独立性只需这张图连通，完全不要求两个最小公倍数相同。
-/

@[expose] public section
namespace Erdos677.JointGraph
open Finset Real JointPrime CutSeries
variable {k m n i j p : ℕ} {u v : ℕ → ℤ}

def edge (m n k i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ k < p ∧ 0 < (m + i).factorization p ∧
    (m + i).factorization p = (n + j).factorization p

/-- 用沿边保持常值的函数刻画连通性。 -/
def connected (m n k : ℕ) : Prop :=
  ∀ u v : ℕ → ℤ, (∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, edge m n k i j → u i = v j) →
    ∃ c : ℤ, ∀ i ∈ Ioc 0 k, u i = c ∧ v i = c

theorem alone (hk : k < p) (hi : i ∈ Ioc 0 k)
    (hv : 0 < (m + i).factorization p) (u : ℕ → ℤ) :
    side m k u p = u i * ((m + i).factorization p : ℤ) := by
  have hi' := mem_Ioc.mp hi
  have hd : p ∣ m + i := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hv
    omega
  apply sum_eq_single_of_mem i hi
  intro j hj hji
  have hj' := mem_Ioc.mp hj
  have hn : ¬p ∣ m + j := by
    intro he
    rcases lt_or_gt_of_ne hji with h|h
    · have := Nat.le_of_dvd (by omega : 0 < m + i - (m + j)) (Nat.dvd_sub hd he)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < m + j - (m + i)) (Nat.dvd_sub he hd)
      omega
  simp [Nat.factorization_eq_zero_of_not_dvd hn]

theorem tied (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (he : edge m n k i j)
    (hz : ∀ p, valuation m n k u v p = 0) : u i = v j := by
  obtain ⟨p,_,hk,hv,hr⟩ := he
  have ht := hz p
  rw [valuation, alone hk hi hv, alone hk hj (hr ▸ hv : 0 < (n + j).factorization p),
    ← hr, sub_eq_zero] at ht
  exact mul_right_cancel₀ (by exact_mod_cast hv.ne') ht

theorem complete (hk : 0 < k) (ha : ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, edge m n k i j) :
    connected m n k := by
  intro u v ht
  have h1 : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by decide,hk⟩
  refine ⟨u 1, fun i hi ↦ ⟨?_,(ht _ h1 i hi (ha _ h1 i hi)).symm⟩⟩
  exact (ht i hi _ h1 (ha i hi _ h1)).trans (ht _ h1 _ h1 (ha _ h1 _ h1)).symm

theorem strict (hk : 0 < k) (hm : n < m) :
    (∑ i ∈ Ioc 0 k, log ((n : ℝ) + i)) < ∑ i ∈ Ioc 0 k, log ((m : ℝ) + i) := by
  apply sum_lt_sum_of_nonempty (show (Ioc 0 k).Nonempty from ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩)
  intro i hi
  have := (mem_Ioc.mp hi).1
  exact log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hm i)

theorem kernel (hk : 0 < k) (hm : n < m) (hc : connected m n k)
    (hz : ∀ p, valuation m n k u v p = 0) :
    ∀ i ∈ Ioc 0 k, u i = 0 ∧ v i = 0 := by
  obtain ⟨c,hc'⟩ := hc u v (fun _ hi _ hj he ↦ tied hi hj he hz)
  have h₁ := JointPrime.recover hm.le hz
  have h₂ (f : ℕ → ℤ) (a : ℕ) (h : ∀ i ∈ Ioc 0 k, f i = c) :
      value k f a = (c : ℝ) * ∑ i ∈ Ioc 0 k, log ((a : ℝ) + i) := by
    rw [value, Finset.mul_sum]
    exact sum_congr rfl fun i hi ↦ by rw [h i hi]
  rw [h₂ u m (fun i hi ↦ (hc' i hi).1), h₂ v n (fun i hi ↦ (hc' i hi).2)] at h₁
  have h0 : c = 0 := by
    by_contra hn
    exact (strict hk hm).ne' (mul_left_cancel₀ (by exact_mod_cast hn : (c : ℝ) ≠ 0) h₁)
  subst c
  exact hc'

theorem independent (hk : 0 < k) (hm : n < m) (hc : connected m n k)
    (he : CutRatio.ratio m n k u v = 1) :
    ∀ i ∈ Ioc 0 k, u i = 0 ∧ v i = 0 := by
  apply kernel hk hm hc
  intro p
  have hr := JointRead.relation (m := m) (n := n) (k := k)
    (F := fun _ : Unit ↦ u) (G := fun _ : Unit ↦ v)
    (z := fun _ ↦ 1) (by simpa using he) p
  simpa [JointBox.read, JointRead.table] using hr

end Erdos677.JointGraph
