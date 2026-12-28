module

public import LeanSmallProblems.Erdos677.SymbolKeep

/-!
# 任意长度、任意预定精度、任意格子下界的真实非碰撞

只对有限格集作一次归纳。所有格子的高部单调不减。
最后沿非共振方向平移，强制第一行等式失败。
-/

@[expose] public section
namespace Erdos677.SymbolDense
open Finset Packets RoughGrid SymbolWitness SymbolInflate SymbolKeep
variable {m n k p Q H s t : ℕ}

def Large (m n k H : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∀ z ∈ S, H < Z m n k z.1 z.2

lemma grow (hk : 2 ≤ k) (hq : 0 < Q) (hm : n + k ≤ m) (ha : Pass m n k p Q)
    (H : ℕ) {S : Finset (ℕ × ℕ)} (hS : S ⊆ grid k) :
    ∃ x y, y + k ≤ x ∧ Pass x y k p Q ∧ Large x y k H S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨m, n, hm, ha, by simp [Large]⟩
  | @insert z S _ ih =>
    obtain ⟨x, y, hg, hh, hs⟩ := ih (Subset.trans (subset_insert ..) hS)
    obtain ⟨hi,hj⟩ := mem_product.mp (hS (mem_insert_self z S))
    let s := x + z.1
    let t := y + z.2
    have ht : t ≤ s := by
      have := mem_Ioc.mp hj
      unfold t s
      omega
    let M := boost x y k Q
    let d := stride x y k s t M
    have hp : 0 < M := Nat.mul_pos (by decide) (SymbolRepeat.positive_mod x y k hq)
    let T := d * (H+1)
    have hd : d ∣ T := dvd_mul_right _ _
    have hb : H < T := Nat.le_mul_of_pos_left _ (positive _ _ _ _ _ hp)
    have hu := Nat.mul_le_mul_right T ht
    refine ⟨x + s * T, y + t * T, by omega, keep hk hg hh hd, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · have hd' : M ∣ T := (dvd_mul_right _ _).trans (base hd)
      exact lt_trans hb (chosen (basic ..) hd' hi hj)
    obtain ⟨hi', hj'⟩ := mem_product.mp (hS (mem_insert_of_mem hw))
    exact (hs _ hw).trans_le (more (basic ..) hd hi' hj').1

theorem finish (hk : 2 ≤ k) (hq : 0 < Q) (hm : n + k ≤ m) (ha : Pass m n k p Q)
    (hbig : Large m n k H (grid k)) (ht : 0 < t) (hs : t ≤ s)
    (hf : SymbolRay.Free m n k s t) (N : ℕ) :
    ∃ T, N < T ∧ N < n + t * T ∧ n + t * T + k ≤ m + s * T ∧
      Pass (m + s * T) (n + t * T) k p Q ∧ Large (m + s * T) (n + t * T) k H (grid k) ∧
      lcmInterval (m + s * T) k ≠ lcmInterval (n + t * T) k := by
  let M := boost m n k Q
  have hM : 0 < M := Nat.mul_pos (by decide) (SymbolRepeat.positive_mod m n k hq)
  let d := stride m n k s t M
  let e := SymbolRay.period m n k s t M
  let B := Nat.lcmUpto k * Height.rows m n k 1
  let T := d * e * (N + B + 1)
  have hd : d ∣ T := (dvd_mul_right _ e).trans (dvd_mul_right _ _)
  have he : e ∣ T := (dvd_mul_left _ d).trans (dvd_mul_right _ _)
  have hb : N + B + 1 ≤ T := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (positive _ _ _ _ _ hM) (SymbolRay.positive hf hM))
  have hu := Nat.mul_le_mul_right T hs
  have hv := Nat.le_mul_of_pos_left T ht
  refine ⟨T, by omega, by omega, by omega, keep hk hm ha hd, ?_,
    SymbolRay.misses (by omega) (by omega) he (by unfold B at hb; omega)⟩
  intro z hz
  obtain ⟨hi, hj⟩ := mem_product.mp hz
  exact (hbig z hz).trans_le (more (basic ..) hd hi hj).1

theorem witness (hk : 4 ≤ k) (hq : 0 < Q) (N H : ℕ) :
    ∃ m n p, N < n ∧ n + k ≤ m ∧ Pass m n k p Q ∧ Large m n k H (grid k) ∧
      lcmInterval m k ≠ lcmInterval n k := by
  obtain ⟨m, n, p, _, hm, ha, _⟩ := unbounded hk hq N
  obtain ⟨x, y, hg, hh, hb⟩ := grow (by omega) hq hm ha H (Subset.refl (grid k))
  obtain ⟨T, _, ht, hu, hv, hw, hne⟩ :=
    finish (by omega) hq hg hh hb (by decide) (le_refl 1) (SymbolRay.straight hg) N
  exact ⟨_, _, p, ht, hu, hv, hw, hne⟩

end Erdos677.SymbolDense
