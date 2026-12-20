module

public import LeanSmallProblems.Erdos677.Resultant

/-!
# 由各格消失阶导出任意有效列集及整张表的幂界

局部条件只涉及整数多项式恒等式。把结式、总次数和系数范数
接到已有的单行 Cert 与全表 witness。
-/

@[expose] public section
namespace Erdos677.Eliminate
open Polynomial Finset Packets Factors
noncomputable section

def size (G : Bi) :=
  ∑ j ∈ G.support, ∑ i ∈ (G.coeff j).support, ((G.coeff j).coeff i).natAbs

def degreeBound (G : Bi) (D : ℕ) :=
  ∀ j ∈ G.support, ∀ i ∈ (G.coeff j).support, i + j ≤ D

def jet (F G : Bi) (i j s : ℕ) : Prop :=
  ∃ (Q : Bi) (U : ℕ → Bi), G = F * Q + ∑ a ∈ range (s + 1),
    (C (X + C (i : ℤ))) ^ a * (X + C (C (j : ℤ))) ^ (s - a) * U a

variable {F G : Bi} {m n k i j s D x B : ℕ}

theorem estimate (hx : 0 < x) (hm : m ≤ x) (hn : n ≤ x) (hd : degreeBound G D) :
    (atPair m n G).natAbs ≤ size G * x ^ D := by
  change (eval₂ (evalRingHom (m : ℤ)) (n : ℤ) G).natAbs ≤ _
  rw [eval₂_eq_sum,sum_def,size,sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  change (eval (m : ℤ) (G.coeff j) * (n : ℤ) ^ j).natAbs ≤ _
  rw [eval_eq_sum,sum_def,sum_mul,sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
    Int.natAbs_natCast,Int.natAbs_natCast,mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hm i) (Nat.pow_le_pow_left hn j)).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right hx (hd j hj i hi))

theorem jet_dvd (hf : atPair m n F = 0) (h : jet F G i j s) :
    (cell m n (i,j) : ℤ) ^ s ∣ atPair m n G := by
  obtain ⟨Q,U,hu⟩ := h
  rw [hu,map_add,map_mul,hf,zero_mul,zero_add,map_sum]
  have hx : atPair m n (C (X + C (i : ℤ))) = (m : ℤ) + i := by
    change eval₂ _ _ (C _) = _
    rw [eval₂_C]
    change eval (m : ℤ) _ = _
    rw [eval_add,eval_X,eval_C]
  have hy : atPair m n (X + C (C (j : ℤ))) = (n : ℤ) + j := by
    rw [map_add]
    change eval₂ (evalRingHom (m : ℤ)) (n : ℤ) X +
      eval₂ (evalRingHom (m : ℤ)) (n : ℤ) (C _) = _
    rw [eval₂_X,eval₂_C]
    change (n : ℤ) + eval (m : ℤ) _ = _
    rw [eval_C]
  apply Finset.dvd_sum
  intro a ha
  rw [map_mul,map_mul,map_pow,map_pow,hx,hy]
  apply dvd_mul_of_dvd_left
  have hw : a + (s - a) = s := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp ha))
  have h₁ : (cell m n (i,j) : ℤ) ∣ (m : ℤ) + i := by
    exact_mod_cast (Nat.gcd_dvd_left (m+i) (n+j))
  have h₂ : (cell m n (i,j) : ℤ) ∣ (n : ℤ) + j := by
    exact_mod_cast (Nat.gcd_dvd_right (m+i) (n+j))
  have hv := mul_dvd_mul (pow_dvd_pow_of_dvd h₁ a) (pow_dvd_pow_of_dvd h₂ (s-a))
  rwa [← pow_add,hw] at hv

structure Aux (F G : Bi) (m D B : ℕ) : Prop where
  positive : 0 < F.natDegree
  obstruction : ¬ m ∣ (F.resultant G).trailingCoeff.natAbs
  deg : degreeBound G D
  norm : size G ≤ B

theorem from_irred (hir : Irreducible (F.map embed)) (hg : G ≠ 0)
    (hd : G.natDegree < F.natDegree) (ht : (F.resultant G).trailingCoeff.natAbs < m)
    (hb : degreeBound G D) (hn : size G ≤ B) : Aux F G m D B :=
  ⟨by omega,fun h ↦ ht.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr
    (trailingCoeff_ne_zero.mpr (res_ne hir hg hd))) h),hb,hn⟩

theorem row_cert {J : Finset ℕ} (hm : 0 < m) (hn : n ≤ m)
    (hf : atPair m n F = 0) (ha : Aux F G m D B)
    (hj : ∀ y ∈ J, ∃ j, n + j = y ∧ jet F G i j s) :
    Cert (m + i) J s D B := by
  refine ⟨atPair m n G,avoid_dvd hm hf ha.positive ha.obstruction,
    (estimate (by omega) (by omega) (by omega) ha.deg).trans
      (Nat.mul_le_mul_right _ ha.norm),?_⟩
  intro y hy
  obtain ⟨j,rfl,h⟩ := hj y hy
  simpa only [cell,Int.natAbs_pow,Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr (jet_dvd hf h)

theorem matrix_cert {e : ℕ × ℕ → ℕ} (hm : 0 < m) (hn : n ≤ m)
    (hf : atPair m n F = 0) (ha : Aux F G m D B)
    (hj : ∀ z ∈ grid k, jet F G z.1 z.2 (e z)) :
    MatrixLaw.witness m n k B D e :=
  ⟨atPair m n G,avoid_dvd hm hf ha.positive ha.obstruction,
    (estimate hm le_rfl hn ha.deg).trans (Nat.mul_le_mul_right _ ha.norm),
    fun z hz ↦ jet_dvd hf (hj z hz)⟩

theorem effective {h : ℕ} {J : Finset ℕ} (hm : 0 < m) (hn : n ≤ m)
    (hf : atPair m n F = 0) (hd : m + i ∣ lcmInterval n k) (hs : J ⊆ Ioc n (n + k))
    (hc : ∀ S ⊆ Ioc n (n + k), ∃ G, Aux F G m (h * #S + (k - 1)) B ∧
      ∀ y ∈ S, ∃ j, n + j = y ∧ jet F G i j (k * h)) :
    capacity (m + i) J ^ (k * h) ≤ B * (m + i) ^ (h * #J + (k - 1)) ∧
    (m + i) ^ (h * #J) ≤ B * (m + i) ^ (k - 1) * capacity (m + i) J ^ (k * h) := by
  apply Factors.sandwich (by omega) hd hs
  intro S hS
  obtain ⟨G,ha,hj⟩ := hc S hS
  exact row_cert hm hn hf ha hj

end
end Erdos677.Eliminate
