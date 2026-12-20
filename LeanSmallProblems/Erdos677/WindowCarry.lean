module

public import LeanSmallProblems.Erdos677.Carry

/-!
# 正反窗口选择尺度

反向和的任意因子若不能整除当前格子，就强迫行列余量之和有下界。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets

variable {m n k i j Z : ℕ}

theorem margin_gcd (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    (rows m n k i).gcd (cols m n k j) = packet m n k (i,j) := by
  unfold rows cols
  rw [← mul_prod_erase _ _ hj,← mul_prod_erase (Ioc 0 k) (fun x ↦ packet m n k (x,j)) hi,
    Nat.gcd_mul_left]
  suffices h : (∏ b ∈ (Ioc 0 k).erase j, packet m n k (i,b)).Coprime
      (∏ a ∈ (Ioc 0 k).erase i, packet m n k (a,j)) by rw [h.gcd_eq_one,mul_one]
  apply Nat.coprime_prod_left_iff.mpr
  intro b hb
  apply Nat.coprime_prod_right_iff.mpr
  intro a ha
  exact Packets.coprime m n le_rfl
    (mem_product.mpr ⟨hi,(mem_erase.mp hb).2⟩)
    (mem_product.mpr ⟨(mem_erase.mp ha).2,hj⟩)
    (fun e ↦ (mem_erase.mp hb).1 (congrArg Prod.snd e))

lemma reduce_edge {x a u : ℕ} (h : x = a * u) : x ≡ a * (u % Z) [MOD Z] :=
  h.symm ▸ Nat.ModEq.mul_left a (show u ≡ u % Z [MOD Z] from (Nat.mod_mod _ _).symm)

theorem normal_carry (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) (hz : m + i ≡ n + j [MOD Z]) :
    low m k i * (rows m n k i % Z) ≡ low n k j * (cols m n k j % Z) [MOD Z] :=
  (reduce_edge (edges he hi).1).symm.trans (hz.trans (reduce_edge (edges he hj).2))

theorem reverse_carry (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k)
    (hz : Z ∣ (m + i) + (n + j)) (hu : ¬ Z ∣ packet m n k (i,j)) :
    let a := rows m n k i % Z
    let b := cols m n k j % Z
    Z ≤ low m k i * a + low n k j * b ∧
    Z ≤ Nat.lcmUpto k * (a + b) := by
  intro a b
  have hd : Z ∣ low m k i * a + low n k j * b := Nat.modEq_zero_iff_dvd.mp
    (((reduce_edge (edges he hi).1).add (reduce_edge (edges he hj).2)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hz))
  have hp : 0 < low m k i * a + low n k j * b := by
    by_contra! h
    have ha : 0 < low m k i := Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)
    have hb : 0 < low n k j := Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)
    apply hu
    rw [← margin_gcd m n hi hj]
    apply Nat.dvd_gcd
    · apply Nat.dvd_of_mod_eq_zero
      change a = 0
      by_contra! ht
      have := Nat.mul_pos ha (Nat.pos_of_ne_zero ht)
      omega
    · apply Nat.dvd_of_mod_eq_zero
      change b = 0
      by_contra! ht
      have := Nat.mul_pos hb (Nat.pos_of_ne_zero ht)
      omega
  refine ⟨Nat.le_of_dvd hp hd,(Nat.le_of_dvd hp hd).trans ?_⟩
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.gcd_le_right _ (Nat.lcmUpto_pos _)))
    (Nat.mul_le_mul_right _ (Nat.gcd_le_right _ (Nat.lcmUpto_pos _)))

end Erdos677.Height
