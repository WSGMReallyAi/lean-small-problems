module

public import LeanSmallProblems.Erdos677.Jets

/-!
# 任意互素矩阵的两组边际等式

只检查每行、每列的乘积与成员的低层因子。两组等式本身能恢复所有格子，
也能判定两段最小公倍数是否相等。
-/

@[expose] public section
namespace Erdos677.Height.Plan
open Finset Packets Signal

variable {m n k i j : ℕ} {U : Plan k}

def rowProd (U : Plan k) (i : ℕ) := ∏ j ∈ Ioc 0 k, U.u (i,j)
def colProd (U : Plan k) (j : ℕ) := ∏ i ∈ Ioc 0 k, U.u (i,j)

def aligned (U : Plan k) (m n : ℕ) :=
  (∀ i ∈ Ioc 0 k, m + i = low m k i * U.rowProd i) ∧
  (∀ j ∈ Ioc 0 k, n + j = low n k j * U.colProd j)

theorem entry (U : Plan k) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    (U.rowProd i).gcd (U.colProd j) = U.u (i,j) := by
  unfold rowProd colProd
  rw [← mul_prod_erase _ _ hj,← mul_prod_erase (Ioc 0 k) (fun x ↦ U.u (x,j)) hi,
    Nat.gcd_mul_left]
  suffices h : (∏ b ∈ (Ioc 0 k).erase j, U.u (i,b)).Coprime
      (∏ a ∈ (Ioc 0 k).erase i, U.u (a,j)) by rw [h.gcd_eq_one,mul_one]
  apply Nat.coprime_prod_left_iff.mpr
  intro b hb
  apply Nat.coprime_prod_right_iff.mpr
  intro a ha
  exact U.pair (mem_product.mpr ⟨hi,(mem_erase.mp hb).2⟩)
    (mem_product.mpr ⟨(mem_erase.mp ha).2,hj⟩)
    (fun e ↦ (mem_erase.mp hb).1 (congrArg Prod.snd e))

theorem line_product {r : ℕ → ℕ}
    (h : ∀ i ∈ Ioc 0 k, m + i = low m k i * r i) :
    lcmInterval m k = Nat.lcmUpto k * ∏ i ∈ Ioc 0 k, r i := by
  have hh := full_mass m m k
  rw [Nat.gcd_self,Overlap.mass,grid,prod_product] at hh
  refine hh.symm.trans (congrArg (Nat.lcmUpto k * ·) (prod_congr rfl fun i hi ↦ ?_))
  exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k))
    (((edges (m := m) rfl hi).1).symm.trans (h i hi))

theorem recover_iff : U.aligned m n ↔ U.realizes m n ∧ lcmInterval m k = lcmInterval n k := by
  constructor
  · intro h
    have he : lcmInterval m k = lcmInterval n k := by
      rw [line_product h.1,line_product h.2]
      unfold rowProd colProd
      rw [prod_comm]
    refine ⟨?_,he⟩
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    have hr : rows m n k i = U.rowProd i :=
      Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k))
        ((edges he hi).1.symm.trans (h.1 i hi))
    have hs : cols m n k j = U.colProd j :=
      Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k))
        ((edges he hj).2.symm.trans (h.2 j hj))
    rw [← margin_gcd m n hi hj,hr,hs,U.entry hi hj]
  · rintro ⟨hu,he⟩
    constructor
    · intro i hi
      exact (edges he hi).1.trans (congrArg (low m k i * ·)
        (prod_congr rfl fun j hj ↦ hu _ (mem_product.mpr ⟨hi,hj⟩)))
    · intro j hj
      exact (edges he hj).2.trans (congrArg (low n k j * ·)
        (prod_congr rfl fun i hi ↦ hu _ (mem_product.mpr ⟨hi,hj⟩)))

theorem direct (hk : 0 < k) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.realizes m n ∧ P m n ∧ lcmInterval m k = lcmInterval n k) ↔
    U.left + k ≤ U.right ∧ U.aligned U.right U.left ∧ P U.right U.left := by
  rw [inverse hk,passes,and_assoc]
  refine and_congr_right fun hm ↦ ?_
  rw [recover_iff]
  constructor
  · rintro ⟨⟨hc,hs⟩,hp⟩
    exact ⟨(sharp hc).mp hs,hp⟩
  · rintro ⟨⟨hu,he⟩,hp⟩
    have hc : U.contains U.right U.left := contains_iff.mpr fun z hz ↦ (hu z hz).symm.dvd
    exact ⟨⟨hc,(sharp hc).mpr ⟨hu,he⟩⟩,hp⟩

end Erdos677.Height.Plan
