module

public import LeanSmallProblems.Erdos677.SymbolOverlap
public import LeanSmallProblems.Erdos677.SymbolRepeat

/-!
# 全部十字方程与任意预定模数的行列检验确实可以同时通过

先用重叠的真实区间，随后保留交叉公因数表并将两段拉开。
新表始终由新的真实起点计算，且其最小公倍数已不相等。
-/

@[expose] public section
namespace Erdos677.SymbolWitness
open Finset Packets Period RoughGrid CrossMatrix CrossRecover SymbolMargins
  SymbolBarrier SymbolRay SymbolTrace SymbolRepeat
variable {k m n m' n' p Q s t : ℕ}

def Pass (m n k p Q : ℕ) :=
  p.Prime ∧ p < k ∧ k < 2 * p ∧ p ∣ coef m n k ∧ coef n m k < coef m n k ∧
  coef n m k * smallProd m k = coef m n k * smallProd n k ∧
  (∀ i ∈ Ioc 0 k, R m k i ≡ (∏ j ∈ Ioc 0 k, Z m n k i j) [MOD Q]) ∧
  (∀ j ∈ Ioc 0 k, R n k j ≡ (∏ i ∈ Ioc 0 k, Z m n k i j) [MOD Q]) ∧
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k,
    lhs k (D₀ m n k) (Z m n k) i j = rhs m n k i j (Z m n k i j)

lemma transport (hk : 2 ≤ k) (hm : n < m) (he : lcmInterval m k = lcmInterval n k)
    (hp : p.Prime) (hl : p < k) (hu : k < 2 * p) (hd : p ∣ coef m n k)
    (hc : coef n m k < coef m n k) (hr : Repeat m n m' n' k Q) :
    Pass m' n' k p Q := by
  have ha : coef n' m' k = coef n m k := by rw [coef, hr.1.1, hr.2.1.1, coef]
  have hb : coef m' n' k = coef m n k := by rw [coef, hr.1.1, hr.2.1.1, coef]
  have hZ (i : ℕ) (hi : i ∈ Ioc 0 k) (j : ℕ) (hj : j ∈ Ioc 0 k) :
      Z m' n' k i j = Z m n k i j := by
    simp only [Z, packet, hr.2.2.1 (i, j) (mem_product.mpr ⟨hi,hj⟩)]
  refine ⟨hp, hl, hu, hb.symm ▸ hd, by rwa [ha, hb], ?_, ?_, ?_, ?_⟩
  · have hs {b c : ℕ} (h : Trace b c k Q) : smallProd c k = smallProd b k :=
      prod_congr rfl fun _ hi => (h.2 _ hi).1
    rw [ha, hb, hs hr.1, hs hr.2.1]
    exact small_balance hk he
  · intro i hi
    rw [prod_congr rfl (hZ i hi), ← row he hi]
    exact (hr.1.2 _ hi).2
  · intro j hj
    rw [prod_congr rfl (fun i hi => hZ i hi j hj), ← col he hj]
    exact (hr.2.1.2 _ hj).2
  intro i hi j hj
  obtain ⟨h₁, h₂⟩ := hr.2.2.2 i hi j hj
  rw [h₁, h₂]
  exact identity hk hm he hi hj

theorem along (hk : 4 ≤ k) (hp : p.Prime) (hl : p < k) (hu : k < 2 * p)
    (he : lcmInterval (n + 1) k = lcmInterval n k)
    (hc : coef n (n + 1) k < coef (n + 1) n k) (hd : p ∣ coef (n + 1) n k)
    (hf : Free (n + 1) n k s t) (ht : 0 < t) (hs : t < s)
    (hq : 0 < Q) (N : ℕ) :
    ∃ T, N < T ∧ n + t * T + k ≤ n + 1 + s * T ∧
      Pass (n + 1 + s * T) (n + t * T) k p Q ∧
      lcmInterval (n + 1 + s * T) k ≠ lcmInterval (n + t * T) k := by
  let H := period (n + 1) n k s t (modulus (n + 1) n k Q)
  let B := Nat.lcmUpto k * Height.rows (n + 1) n k 1
  let T := H * (N + k + B + 1)
  have hdT : H ∣ T := dvd_mul_right _ _
  have hx : N + k + B + 1 ≤ T := Nat.le_mul_of_pos_left _ (positive hf (positive_mod _ _ _ hq))
  have hgap := Nat.mul_le_mul_right T (show t + 1 ≤ s by omega)
  rw [add_mul, one_mul] at hgap
  refine ⟨T, by omega, by omega, ?_, SymbolRay.misses (by omega) (by omega) hdT
    (by unfold B at hx; omega)⟩
  exact transport (by omega) (by omega) he hp hl hu hd hc (retain (by omega) hdT)

lemma free (n k t : ℕ) (ht : n + k < t) : Free (n + 1) n k (t + 1) t := by
  rintro ⟨i, j⟩ hz
  simp only [grid, mem_product, mem_Ioc] at hz
  simp only [weight, det, Int.natAbs_pos, sub_ne_zero, Nat.cast_add, Nat.cast_one]
  norm_cast
  intro h
  rw [add_mul, one_mul] at h
  rcases lt_or_ge (n + 1 + i) (n + j) with h'|h'
  · have hle := Nat.mul_le_mul_left t h'.le
    omega
  by_cases he : n + 1 + i = n + j
  · rw [he] at h
    omega
  have hv := Nat.mul_le_mul_left t (show n + j + 1 ≤ n + 1 + i by omega)
  rw [mul_add, mul_one] at hv
  omega

theorem unbounded (hk : 4 ≤ k) (hq : 0 < Q) (N : ℕ) :
    ∃ m n p, N < n ∧ n + k ≤ m ∧ Pass m n k p Q ∧ lcmInterval m k ≠ lcmInterval n k := by
  obtain ⟨n, p, hp, hl, hu, _, he, hc, hd⟩ := SymbolOverlap.start hk
  let t := n + k + 1
  obtain ⟨T, hT, hgap, hpass, hne⟩ :=
    along hk hp hl hu he hc hd (free n k t (by unfold t; omega))
      (by unfold t; omega) (by omega) hq N
  have := Nat.le_mul_of_pos_left T (show 0 < t by unfold t; omega)
  exact ⟨_, _, p, by omega, hgap, hpass, hne⟩

theorem recovered (hk : 2 ≤ k) (hm : n + k ≤ m) (h : Pass m n k p Q) :
    SignTurn.Same k (CrossStrip.layer p (Z m n k)) (SignTurn.turn k p (data m n k p)) := by
  obtain ⟨_, _, hu, hd, _, _, _, _, he⟩ := h
  have hp : p ∣ D₀ m n k := dvd_mul_of_dvd_right hd _
  have hx := signs_layer m n (hp.trans (coefficient hk (by omega)))
  apply SignTurn.recover hu.le hx
  intro i hi j hj
  have ht := he i hi j hj
  rw [CrossStrip.decompose hu.le hp hi hj (hx i hi j hj)] at ht
  exact solve (SignTurn.preserves p hx i hi j hj) (signs_rhs m n hk hi hj) ht

end Erdos677.SymbolWitness
