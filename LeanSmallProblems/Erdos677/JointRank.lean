module

public import LeanSmallProblems.Erdos677.JointRead

/-!
# 任意有符号行列组合的联合秩

在每一列两侧总指数相同的条件下，将有限阶幂和的分离传递到全部素数的赋值矩阵。
最后一个结论不要求待排除的乘法关系有任何指数界。
-/

@[expose] public section
namespace Erdos677.JointRank
open Finset CutSeries JointRead JointInitial CutPacking
variable {ι : Type*} [Fintype ι] {k m n N W L C : ℕ} {F G : ι → ℕ → ℤ}

def visible (k N : ℕ) (F G : ι → ℕ → ℤ) : Prop :=
  ∀ z : ι → ℤ, (∀ r ≤ N, moment k (combine F z) r = 0 ∧ moment k (combine G z) r = 0) →
    z = 0

structure Data (m n k N W L : ℕ) (F G : ι → ℕ → ℤ) : Prop where
  hk : 0 < k
  hm : n + k ≤ m
  hn : 2 * k ≤ n
  hd : lcmInterval m k ∣ lcmInterval n k
  hl : small m n k W
  ht : CutApply.height m n k N W
  hw : L * cost k F G ≤ W
  hb : ∀ j, total k (F j) = total k (G j)

def enough (s L C : ℕ) : Prop := (2 * (L * C) + 1) ^ (s - 1) < (L + 1) ^ s

theorem readings (h : Data m n k N W L F G) {z : ι → ℤ} (hz : ∀ j, (z j).natAbs ≤ L)
    (he : ∀ p, JointBox.read (table m n k F G p) z = 0) :
    ∀ r ≤ N, moment k (combine F z) r = 0 ∧ moment k (combine G z) r = 0 := by
  have hv := JointPrime.recover (show n ≤ m by have := h.hm; omega)
    (k := k) (u := combine F z) (v := combine G z)
    (fun p ↦ (evaluate F G z m n k p).trans (he p))
  have hw := h.hw
  rw [cost, sum_add_distrib, mul_add] at hw
  exact JointInitial.initial h.hk h.hm h.hn h.hd h.hl h.ht
    ((JointRead.size F k hz).trans (by omega)) ((JointRead.size G k hz).trans (by omega))
    (balance h.hb z) hv

theorem detects (h : Data m n k N W L F G) (hi : visible k N F G) :
    JointBox.short (table m n k F G) L :=
  fun z hz he ↦ hi z (readings h hz he)

theorem bound (h : Data m n k N W L F G) (hi : visible k N F G) :
    (L + 1) ^ Fintype.card ι ≤
      (2 * (L * (cost k F G * Nat.log 2 (m + k))) + 1) ^
        JointBox.dimension (table m n k F G) :=
  JointBox.rank_bound (detects h hi) (width (by have := h.hm; omega) k F G)

theorem full (h : Data m n k N W L F G) (hi : visible k N F G)
    (he : enough (Fintype.card ι) L (cost k F G * Nat.log 2 (m + k))) :
    Submodule.span ℚ (Set.range (JointBox.row (table m n k F G))) = ⊤ :=
  JointBox.full (detects h hi) (width (by have := h.hm; omega) k F G) he

/-- 参数和列族确定之后，所有整数指数同时适用。 -/
theorem independent (h : Data m n k N W L F G) (hi : visible k N F G)
    (hl : enough (Fintype.card ι) L (cost k F G * Nat.log 2 (m + k)))
    {z : ι → ℤ} (he : ∏ j, CutRatio.ratio m n k (F j) (G j) ^ z j = 1) :
    z = 0 :=
  JointBox.faithful (full h hi hl) (relation he)

end Erdos677.JointRank
