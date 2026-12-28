module

public import LeanSmallProblems.Erdos677.Matrix
public import LeanSmallProblems.Erdos677.PascalShare

/-!
# 同一张跨段公因数表的精确条件

共同部分和两起点对它的余数恰好决定全表。
沿没有恒等重合项的有理方向，可以同时固定全表及任给的有限模数。
-/

@[expose] public section
namespace Erdos677.PascalCells
open Finset Packets PascalPeak PascalPack PascalShare

variable {a b n m k r u v Q d x y : ℕ}

def shared (a b k : ℕ) := (lcmInterval a k).gcd (lcmInterval b k)

def same (a b n m k : ℕ) := ∀ z ∈ grid k, cell a b z = cell n m z

theorem read (a b k : ℕ) : (grid k).lcm (cell a b) = shared a b k := by
  rw [grid,MatrixLaw.rectangle a b (k := k) (by exact subset_rfl) (by exact subset_rfl),
    MatrixLaw.full,MatrixLaw.full,shared]

theorem part {z : ℕ × ℕ} (hz : z ∈ grid k) : cell a b z ∣ shared a b k := by
  rw [← read]
  exact dvd_lcm hz

theorem retain (ha : a ≡ n [MOD Q]) (hb : b ≡ m [MOD Q]) (hd : a.gcd b ∣ Q) :
    a.gcd b ∣ n.gcd m := by
  apply Nat.dvd_gcd
  · exact Nat.modEq_zero_iff_dvd.mp
      ((ha.symm.of_dvd hd).trans (Nat.gcd_dvd_left _ _).modEq_zero_nat)
  · exact Nat.modEq_zero_iff_dvd.mp
      ((hb.symm.of_dvd hd).trans (Nat.gcd_dvd_right _ _).modEq_zero_nat)

theorem joinCongr {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∀ z ∈ s, x ≡ y [MOD f z]) : x ≡ y [MOD s.lcm f] := by
  rcases le_total x y with h₁ | h₁
  · exact (Nat.modEq_iff_dvd' h₁).mpr (Finset.lcm_dvd fun z hz => (h z hz).dvd')
  · exact ((Nat.modEq_iff_dvd' h₁).mpr (Finset.lcm_dvd fun z hz => (h z hz).symm.dvd')).symm

theorem profile : same a b n m k ↔ shared a b k = shared n m k ∧
    a ≡ n [MOD shared a b k] ∧ b ≡ m [MOD shared a b k] := by
  constructor
  · intro h
    rw [← read,← read]
    refine ⟨Finset.lcm_congr rfl h,joinCongr ?_,joinCongr ?_⟩
    · intro z hz
      apply Nat.ModEq.add_right_cancel' z.1
      exact (Nat.gcd_dvd_left (a + z.1) (b + z.2)).modEq_zero_nat.trans
        (show cell a b z ∣ n + z.1 by rw [h z hz]; exact Nat.gcd_dvd_left _ _).zero_modEq_nat
    · intro z hz
      apply Nat.ModEq.add_right_cancel' z.2
      exact (Nat.gcd_dvd_right (a + z.1) (b + z.2)).modEq_zero_nat.trans
        (show cell a b z ∣ m + z.2 by rw [h z hz]; exact Nat.gcd_dvd_right _ _).zero_modEq_nat
  · rintro ⟨he,ha,hb⟩ z hz
    exact Nat.dvd_antisymm (retain (ha.add_right z.1) (hb.add_right z.2) (part hz))
      (retain (ha.symm.add_right z.1) (hb.symm.add_right z.2) ((part hz).trans he.symm.dvd))

theorem det (a b u v : ℕ) : a.gcd b ∣ u * b - v * a :=
  Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)

theorem ray (hk : v * (a + k) < u * b) (hq : 0 < Q) :
    ∃ T, 0 < T ∧ Q ∣ T ∧ ∀ t, same a b (a + u * (T * t)) (b + v * (T * t)) k := by
  let f (z : ℕ × ℕ) := u * (b + z.2) - v * (a + z.1)
  have hf (z : ℕ × ℕ) (hz : z ∈ grid k) : 0 < f z := by
    have hi := (mem_Ioc.mp (mem_product.mp hz).1).2
    exact Nat.sub_pos_of_lt ((Nat.mul_le_mul_left _ (by omega : a + z.1 ≤ a + k)).trans_lt
      (hk.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))))
  let T := Q * ∏ z ∈ grid k, f z
  refine ⟨T,Nat.mul_pos hq (Finset.prod_pos hf),dvd_mul_right _ _,fun t z hz => ?_⟩
  have hd : f z ∣ T * t := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_prod_of_mem f hz) Q) t
  have h₁ : a + z.1 ≡ a + u * (T * t) + z.1 [MOD f z] := by
    simpa using ((dvd_mul_of_dvd_right hd u).zero_modEq_nat.add_left a).add_right z.1
  have h₂ : b + z.2 ≡ b + v * (T * t) + z.2 [MOD f z] := by
    simpa using ((dvd_mul_of_dvd_right hd v).zero_modEq_nat.add_left b).add_right z.2
  apply Nat.dvd_antisymm (retain h₁ h₂ (det _ _ _ _))
  apply retain h₁.symm h₂.symm
  have he : u * (b + v * (T * t) + z.2) - v * (a + u * (T * t) + z.1) = f z := by
    rw [show u * (b + v * (T * t) + z.2) = u * (b + z.2) + u * v * (T * t) by ring,
      show v * (a + u * (T * t) + z.1) = v * (a + z.1) + u * v * (T * t) by ring,
      Nat.add_sub_add_right]
  exact (det _ _ u v).trans he.dvd

end Erdos677.PascalCells
