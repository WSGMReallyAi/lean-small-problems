module

public import LeanSmallProblems.Erdos677.JointJump

/-!
# 加入总次数读数，处理非配对的行与列

一列可以只取行，也可以只取列。只对整个关系要求两侧总次数相同。
-/

@[expose] public section
namespace Erdos677.JointDegree
open Finset JointRead JointInitial JointPrime CutPacking CutSeries
variable {ι : Type*} [Fintype ι] {k m n N W L : ℕ} {F G : ι → ℕ → ℤ}

def augmented (m n k : ℕ) (F G : ι → ℕ → ℤ) : Option ℕ → ι → ℤ
  | none => fun j ↦ total k (F j) - total k (G j)
  | some p => table m n k F G p

theorem degree (k : ℕ) (F : ι → ℕ → ℤ) (z : ι → ℤ) :
    total k (combine F z) = ∑ j, z j * total k (F j) := by
  unfold combine total
  simp only [Finset.mul_sum]
  rw [sum_comm]

theorem balanced (m n k : ℕ) (F G : ι → ℕ → ℤ) (z : ι → ℤ) :
    JointBox.read (augmented m n k F G none) z = 0 ↔
      total k (combine F z) = total k (combine G z) := by
  simp only [JointBox.read, augmented, mul_sub, sum_sub_distrib, degree, sub_eq_zero]

theorem width (hm : n ≤ m) (k : ℕ) (F G : ι → ℕ → ℤ) (p : Option ℕ) :
    ∑ j, (augmented m n k F G p j).natAbs ≤ cost k F G * (Nat.log 2 (m + k) + 1) := by
  cases p with
  | none =>
    refine le_trans (b := cost k F G) (sum_le_sum ?_) (by simp [mul_add])
    intro j _
    exact (Int.natAbs_sub_le _ _).trans (add_le_add (Int.natAbs_sum_le _ _) (Int.natAbs_sum_le _ _))
  | some p =>
    exact (JointRead.width hm k F G p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

structure Data (m n k N W L : ℕ) (F G : ι → ℕ → ℤ) : Prop where
  hk : 0 < k
  hm : n + k ≤ m
  hn : 2 * k ≤ n
  hd : lcmInterval m k ∣ lcmInterval n k
  hl : small m n k W
  ht : CutApply.height m n k N W
  hw : L * cost k F G ≤ W

theorem detects (h : Data m n k N W L F G) (hi : JointRank.visible k N F G) :
    JointBox.short (augmented m n k F G) L := by
  intro z hz he
  have hv := JointPrime.recover (show n ≤ m by have := h.hm; omega)
    (k := k) (u := combine F z) (v := combine G z)
    (fun p ↦ (evaluate F G z m n k p).trans (he (some p)))
  have hw := h.hw
  rw [cost, sum_add_distrib, mul_add] at hw
  exact hi z (JointInitial.initial h.hk h.hm h.hn h.hd h.hl h.ht
    ((JointRead.size F k hz).trans (by omega)) ((JointRead.size G k hz).trans (by omega))
    ((balanced m n k F G z).mp (he none)) hv)

theorem full (h : Data m n k N W L F G) (hi : JointRank.visible k N F G)
    (he : JointRank.enough (Fintype.card ι) L (cost k F G * (Nat.log 2 (m + k) + 1))) :
    Submodule.span ℚ (Set.range (JointBox.row (augmented m n k F G))) = ⊤ :=
  JointBox.full (detects h hi) (width (by have := h.hm; omega) k F G) he

/-- 允许任意大指数，允许在读入所有列后才满足总指数相同。 -/
theorem unique (h : Data m n k N W L F G) (hi : JointRank.visible k N F G)
    (hl : JointRank.enough (Fintype.card ι) L (cost k F G * (Nat.log 2 (m + k) + 1)))
    {z : ι → ℤ} (hb : total k (combine F z) = total k (combine G z))
    (he : CutRatio.ratio m n k (combine F z) (combine G z) = 1) : z = 0 := by
  apply JointBox.faithful (full h hi hl)
  rintro (_ | p)
  · exact (balanced m n k F G z).mpr hb
  · let U : Unit → ℕ → ℤ := fun _ ↦ combine F z
    let V : Unit → ℕ → ℤ := fun _ ↦ combine G z
    have hr := JointRead.relation (m := m) (n := n) (k := k) (F := U) (G := V)
      (z := fun _ ↦ 1) (by simpa [U,V] using he) p
    change JointBox.read (table m n k F G p) z = 0
    rw [← evaluate]
    simpa [JointBox.read, table, U, V] using hr

end Erdos677.JointDegree
