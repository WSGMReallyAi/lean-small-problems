module

public import LeanSmallProblems.Erdos677.SymbolBorder

/-!
# 在给定行列读数下解全部十字方程

一般的符号表修正定理。边界相同足以保证只改变一层且保持其行列乘积。
-/

@[expose] public section
namespace Erdos677.SymbolRepair
open Finset SignTurn
variable {k p : ℕ} {X L S T : ℕ → ℕ → ℤ}

def Repairs (k p : ℕ) (X S T Y : ℕ → ℕ → ℤ) :=
  Signs k Y ∧ Margins k Y (rows k X) (cols k X) ∧ Same k (S * turn k p Y) T

lemma product (hs : Signs k S) (ht : Signs k T) : Signs k (S * T) := by
  intro i hi j hj
  simp only [Pi.mul_apply, mul_pow, hs i hi j hj, ht i hi j hj, one_mul]

lemma divide (hs : Signs k S) (he : Same k T (S * X)) :
    Same k X (S * T) := by
  intro i hi j hj
  simp only [he i hi j hj, Pi.mul_apply, ← mul_assoc, ← sq, hs i hi j hj, one_mul]

lemma vanish (hx : Signs k X) (hl : Signs k L) (he : Same k L (S * X)) : Signs k S := by
  intro i hi j hj
  have h := hl i hi j hj
  rw [he i hi j hj, Pi.mul_apply, Pi.mul_apply, mul_pow, hx i hi j hj, mul_one] at h
  exact h

lemma restore (hs : Signs k S) (he : Same k X (S * T)) : Same k (S * X) T := by
  intro i hi j hj
  simp only [he i hi j hj, Pi.mul_apply, ← mul_assoc, ← sq, hs i hi j hj, one_mul]

lemma transfer {f g h t : ℕ → ℤ} (hs : ∀ i ∈ Ioc 0 k, f i ^ 2 = 1)
    (he : ∀ i ∈ Ioc 0 k, g i = f i * h i)
    (hb : (∏ i ∈ Ioc 0 k, g i) = ∏ i ∈ Ioc 0 k, t i) :
    (∏ i ∈ Ioc 0 k, f i * t i) = ∏ i ∈ Ioc 0 k, h i := by
  rw [prod_mul_distrib, ← hb, prod_congr rfl he, prod_mul_distrib, ← mul_assoc, ← sq,
    ← prod_pow, prod_eq_one hs, one_mul]

theorem repair (hp : k ≤ 2 * p) (hx : Signs k X) (hl : Signs k L) (ht : Signs k T)
    (he : Same k L (S * turn k p X)) (hb : Margins k L (rows k T) (cols k T)) :
    Repairs k p X S T (turn k p (S * T)) := by
  have hs := vanish (preserves p hx) hl he
  have hy := product hs ht
  refine ⟨preserves p hy, ⟨?_, ?_⟩, restore hs (inverse hp hy)⟩
  · intro i hi
    rw [row_turn hp hy hi]
    have hi' := inside hi p
    have eq : rows k (S * T) (mate k p i) = rows k (turn k p X) (mate k p i) :=
      transfer (h := turn k p X (mate k p i)) (hs _ hi') (he _ hi') (hb.1 _ hi')
    rw [eq, row_turn hp hx hi', twice hp hi]
  intro j hj
  rw [col_turn hp hy hj]
  have hj' := inside hj p
  have eq : cols k (S * T) (mate k p j) = cols k (turn k p X) (mate k p j) :=
    transfer (f := fun i => S i (mate k p j)) (h := fun i => turn k p X i (mate k p j))
      (fun i hi => hs i hi _ hj') (fun i hi => he i hi _ hj') (hb.2 _ hj')
  rw [eq, col_turn hp hx hj', twice hp hj]

theorem unique {Y : ℕ → ℕ → ℤ} (hp : k ≤ 2 * p) (hs : Signs k S)
    (hy : Repairs k p X S T Y) : Same k Y (turn k p (S * T)) :=
  recover hp hy.1 (divide hs (fun i hi j hj => (hy.2.2 i hi j hj).symm))

end Erdos677.SymbolRepair
