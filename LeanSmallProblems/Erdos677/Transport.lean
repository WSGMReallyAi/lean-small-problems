module

public import LeanSmallProblems.Erdos677.Signal

/-!
# 完整素数幂分配与约去公共低层后的矩阵

给任意有限格集，满额的互素分配必逐格包含约化表。所有格子的额外因子
合起来恰好等于公共低层，因而非负整数加权的代价只由最大权决定。
-/

@[expose] public section
namespace Erdos677.Transport
open Finset Packets

variable {ι : Type*} {E : Finset ι} {u v : ι → ℕ} {L : ℕ}

theorem compare (hl : 0 < L) (hu : ∀ i ∈ E, 0 < u i)
    (hc : (↑E : Set ι).Pairwise (fun i j ↦ (v i).Coprime (v j)))
    (hd : ∀ i ∈ E, v i ∣ L * u i) (ht : ∏ i ∈ E, v i = L * ∏ i ∈ E, u i)
    {S : Finset ι} (hs : S ⊆ E) :
    (∏ i ∈ S, u i) ∣ (∏ i ∈ S, v i) ∧ (∏ i ∈ S, v i) ∣ L * ∏ i ∈ S, u i := by
  classical
  have upper {A : Finset ι} (ha : A ⊆ E) : (∏ i ∈ A, v i) ∣ L * ∏ i ∈ A, u i := by
    apply prod_dvd_of_isRelPrime
    · exact fun _ hi _ hj h ↦ Nat.coprime_iff_isRelPrime.mp (hc (ha hi) (ha hj) h)
    exact fun i hi ↦ (hd i (ha hi)).trans (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem u hi))
  refine ⟨?_,upper hs⟩
  have hs' : E \ S ⊆ E := sdiff_subset
  apply Nat.dvd_of_mul_dvd_mul_left
    (Nat.mul_pos hl (prod_pos (s := E \ S) (f := u) fun i hi ↦ hu i (hs' hi)))
  rw [mul_assoc,prod_sdiff hs,← ht,← prod_sdiff (f := v) hs]
  exact Nat.mul_dvd_mul_right (upper hs') _

theorem split (hl : 0 < L) (hu : ∀ i ∈ E, 0 < u i)
    (hc : (↑E : Set ι).Pairwise (fun i j ↦ (v i).Coprime (v j)))
    (hd : ∀ i ∈ E, v i ∣ L * u i) (ht : ∏ i ∈ E, v i = L * ∏ i ∈ E, u i) :
    ∃ b : ι → ℕ, (∀ i ∈ E, v i = u i * b i) ∧ ∏ i ∈ E, b i = L := by
  classical
  have hv (i) (hi : i ∈ E) : u i ∣ v i := by
    simpa using (compare hl hu hc hd ht (singleton_subset_iff.mpr hi)).1
  have h (i) (hi : i ∈ E) := (Nat.mul_div_cancel' (hv i hi)).symm
  refine ⟨fun i ↦ v i / u i,h,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (prod_pos hu)
  rw [← prod_mul_distrib,← prod_congr rfl h,ht,mul_comm]

theorem weighted {k m n R : ℕ} {w e : ℕ × ℕ → ℕ}
    (he : lcmInterval m k = lcmInterval n k)
    (hc : (↑(grid k) : Set (ℕ × ℕ)).Pairwise (fun i j ↦ (w i).Coprime (w j)))
    (hd : ∀ z ∈ grid k, w z ∣ cell m n z)
    (ht : ∏ z ∈ grid k, w z = lcmInterval m k) (hr : ∀ z ∈ grid k, e z ≤ R) :
    (∏ z ∈ grid k, packet m n k z ^ e z) ∣ (∏ z ∈ grid k, w z ^ e z) ∧
    (∏ z ∈ grid k, w z ^ e z) ∣ Nat.lcmUpto k ^ R * ∏ z ∈ grid k, packet m n k z ^ e z := by
  have hh := Signal.full_mass m n k
  rw [← he,Nat.gcd_self] at hh
  obtain ⟨b,hb,hl⟩ := split (Nat.lcmUpto_pos k) (u := packet m n k)
    (fun _ hz ↦ packet_pos _ _ _ hz) hc
    (fun z hz ↦ (hd z hz).trans (cell_dvd _ _ _ _)) (ht.trans hh.symm)
  have hf (z) (hz : z ∈ grid k) : w z ^ e z = packet m n k z ^ e z * b z ^ e z := by
    rw [hb z hz,mul_pow]
  rw [prod_congr rfl hf,prod_mul_distrib]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [mul_comm (Nat.lcmUpto k ^ R),← hl,← prod_pow]
  exact Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ fun z hz ↦ pow_dvd_pow _ (hr z hz))

/-- Kapre 命题 5 的逐格下界一旦成立，缺少有效边就给出起点上界。
无需在本引理中预设代数次数条件。 -/
theorem missing {k m n C r : ℕ} {w : ℕ × ℕ → ℕ} {z : ℕ × ℕ}
    (hd : w z ∣ cell m n z) (hn : n ≤ C * w z ^ r)
    (hu : packet m n k z = 1) : n ≤ C * Nat.lcmUpto k ^ r := by
  have h := hd.trans (cell_dvd m n k z)
  rw [hu,mul_one] at h
  exact hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd (Nat.lcmUpto_pos _) h) _))

end Erdos677.Transport
