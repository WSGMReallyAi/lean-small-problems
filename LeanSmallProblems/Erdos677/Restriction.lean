module

public import LeanSmallProblems.Erdos677.ScoreHeight

/-!
# 无放大门槛的参数限制和任意单格限制

消去未知起点。允许的参数必须落在仅由行列多项式和长度决定的有限因子集中。
-/

@[expose] public section
namespace Erdos677.Path
open Finset Polynomial Packets Period Erdos677.Height
noncomputable section

variable {k m n i j t : ℕ}

def allowed (k i j : ℕ) (p q : ℤ[X]) : Finset ℕ :=
  let D := (Nat.lcmUpto k).divisors
  D.biUnion fun a ↦ D.biUnion fun b ↦ D.biUnion fun A ↦ D.biUnion fun B ↦
    (difference k A B (start a i p) (start b j q)).trailingCoeff.natAbs.divisors

theorem restrict {p q : ℤ[X]} (hk : 0 < k) (hm : n + k ≤ m) (ht : 0 < t)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (hx : p.eval (t : ℤ) = rows m n k i) (hy : q.eval (t : ℤ) = cols m n k j)
    (he : lcmInterval m k = lcmInterval n k) :
    t ∈ allowed k i j p q := by
  obtain ⟨hp₁,hp₂⟩ := margins hk hm ht hi hj hp hq hx hy he
  have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  have hh : coef n m k * coef m n k ∣ Nat.lcmUpto k :=
    hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have mem {d : ℕ} (h : d ∣ Nat.lcmUpto k) :=
    Nat.mem_divisors.mpr ⟨h,(Nat.lcmUpto_pos _).ne'⟩
  exact mem_biUnion.mpr ⟨low m k i,mem (Nat.gcd_dvd_right _ _),mem_biUnion.mpr
    ⟨low n k j,mem (Nat.gcd_dvd_right _ _),mem_biUnion.mpr
      ⟨coef n m k,mem ((dvd_mul_right _ _).trans hh),mem_biUnion.mpr
        ⟨coef m n k,mem ((dvd_mul_left _ _).trans hh),Nat.mem_divisors.mpr ⟨hp₂,hp₁.ne'⟩⟩⟩⟩⟩

lemma positive_degree {f : ℕ → ℤ[X]} (hi : i ∈ Ioc 0 k)
    (hp : 0 < (f i).natDegree) (hn : ∀ j ∈ Ioc 0 k, f j ≠ 0) :
    0 < (∏ j ∈ Ioc 0 k, f j).natDegree := by
  rw [natDegree_prod _ _ hn]
  exact hp.trans_le (single_le_sum (f := fun j ↦ (f j).natDegree) (fun _ _ ↦ Nat.zero_le _) hi)

theorem family {P : ℕ → ℕ → ℤ[X]} (hk : 0 < k) (hm : n + k ≤ m) (ht : 0 < t)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (hv : 0 < (P i j).natDegree)
    (hu : ∀ a ∈ Ioc 0 k, ∀ b ∈ Ioc 0 k, (P a b).eval (t : ℤ) = packet m n k (a, b))
    (he : lcmInterval m k = lcmInterval n k) :
    t ∈ allowed k i j (∏ b ∈ Ioc 0 k, P i b) (∏ a ∈ Ioc 0 k, P a j) := by
  have hn (a) (ha : a ∈ Ioc 0 k) (b) (hb : b ∈ Ioc 0 k) : P a b ≠ 0 := by
    intro h
    have hp : 0 < packet m n k (a, b) := packet_pos _ _ _ (mem_product.mpr ⟨ha,hb⟩)
    have hh := hu a ha b hb
    rw [h,eval_zero] at hh
    omega
  apply restrict hk hm ht hi hj (positive_degree hj hv (hn i hi))
    (positive_degree hi hv (fun a ha ↦ hn a ha j hj)) _ _ he
  · rw [rows,eval_prod,Nat.cast_prod]
    exact prod_congr rfl (hu i hi)
  · rw [cols,eval_prod,Nat.cast_prod]
    exact prod_congr rfl fun a ha ↦ hu a ha j hj

def line (r : ℕ) : ℤ[X] := C (r : ℤ) * X

/-- 只读同一行与同一列的其余格子，得到当前格子的有限候选集。 -/
theorem single (hk : 0 < k) (hm : n + k ≤ m)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) :
    packet m n k (i,j) ∈ allowed k i j
      (line (∏ b ∈ (Ioc 0 k).erase j, packet m n k (i,b)))
      (line (∏ a ∈ (Ioc 0 k).erase i, packet m n k (a,j))) := by
  have hp : 0 < ∏ b ∈ (Ioc 0 k).erase j, packet m n k (i,b) :=
    prod_pos fun _ hb ↦ packet_pos _ _ _ (mem_product.mpr ⟨hi,(mem_erase.mp hb).2⟩)
  have hq : 0 < ∏ a ∈ (Ioc 0 k).erase i, packet m n k (a,j) :=
    prod_pos fun _ ha ↦ packet_pos _ _ _ (mem_product.mpr ⟨(mem_erase.mp ha).2,hj⟩)
  apply restrict hk hm (packet_pos _ _ _ (mem_product.mpr ⟨hi,hj⟩)) hi hj _ _ _ _ he
  · rw [line,natDegree_C_mul (by positivity),natDegree_X]; decide
  · rw [line,natDegree_C_mul (by positivity),natDegree_X]; decide
  · rw [line,eval_mul,eval_C,eval_X,← Nat.cast_mul,rows,prod_erase_mul _ _ hj]
  · rw [line,eval_mul,eval_C,eval_X,← Nat.cast_mul,cols,prod_erase_mul _ _ hi]

end
end Erdos677.Path
