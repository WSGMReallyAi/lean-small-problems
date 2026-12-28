module

public import LeanSmallProblems.Erdos677.AbcInput
public import LeanSmallProblems.Erdos677.ContactDense

/-!
# 奇数长度的中心格把两条指数方向相反的界接起来

在 1/(k h) 一个增量上使用 abc。局部结论对任何有公共尺度下界的长度也适用。
-/

@[expose] public section
namespace Erdos677.AbcOdd
open RatioGap AbcInput Packets Finset
variable {k m n h C K g : ℕ}

lemma combine {F : ℕ} (hm : 0 < m) (hl : m ≤ C * g ^ h)
    (hu : (g ^ 2) ^ (k * h + 1) ≤ F * m ^ k) :
    m ^ k * g ^ 2 ≤ C ^ (2 * k) * F := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm (n := k))
  calc
    _ = m ^ (2 * k) * g ^ 2 := by rw [mul_comm 2 k, pow_mul, sq (m^k)]; ring
    _ ≤ (C * g ^ h) ^ (2 * k) * g ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)
    _ = C ^ (2 * k) * (g ^ 2) ^ (k * h + 1) := by
      rw [mul_pow, pow_succ (g^2) (k*h), ← pow_mul g h, ← pow_mul g 2,
        show h * (2 * k) = 2*(k * h) by ring]
      ring
    _ ≤ C ^ (2 * k) * (F * m ^ k) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

theorem threshold (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hh : 0 < h) (hi : At (k * h) K)
    (hx : g ∣ center m k) (hy : g ∣ center n k) (hl : m ≤ C * g ^ h) :
    m ^ k * g ^ 2 ≤ C ^ (2 * k) * factor k (k * h) K := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  have hr : 0 < k * h := Nat.mul_pos (by omega) hh
  exact combine (by omega) hl (center_bound hr hi hk hm he
    (hp.trans (mul_comm _ _)) (hq.trans (mul_comm _ _)))

lemma center_cell (hk : 3 ≤ k) (ho : Odd k) :
    ∃ C : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k →
      m ≤ C * (center m k).gcd (center n k) ^ ContactCover.order k := by
  obtain ⟨C,hC⟩ := ContactDense.uniform (by omega : 0 < k)
  obtain ⟨l, rfl⟩ := ho
  let i := l+1
  have hi : i ∈ Ioc 0 (2 * l + 1) := mem_Ioc.mpr (by unfold i; omega)
  refine ⟨C, fun m n hm he => ?_⟩
  have hu (x : ℕ) : x + i ∣ center x (2 * l + 1) := ⟨2, by unfold center i; omega⟩
  have hg : packet m n (2 * l + 1) (i, i) ∣ (center m (2 * l + 1)).gcd (center n (2 * l + 1)) :=
    (packet_dvd ..).trans (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (hu m))
      ((Nat.gcd_dvd_right _ _).trans (hu n)))
  exact (hC m n hm he (i, i) (mem_product.mpr ⟨hi,hi⟩)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by unfold center; omega)) hg) _))

theorem odd (hk : 3 ≤ k) (ho : Odd k) :
    ∃ C : ℕ, ∀ K, At (k * ContactCover.order k) K →
      ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k →
        m ^ k * ((center m k).gcd (center n k)) ^ 2 ≤
          C ^ (2 * k) * factor k (k * ContactCover.order k) K := by
  obtain ⟨C,hC⟩ := center_cell hk ho
  exact ⟨C,fun _ hi _ _ hm he =>
    threshold hk hm he (by unfold ContactCover.order; omega) hi
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (hC _ _ hm he)⟩

end Erdos677.AbcOdd
