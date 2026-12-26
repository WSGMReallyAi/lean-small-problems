module

public import LeanSmallProblems.Erdos677.Deficit

/-!
# 无须预设最小公倍数不同的候选分离界

两组系数没有通过的部分可以重叠。只需计算缺失乘积的最小公倍数。
-/

@[expose] public section
namespace Erdos677.Deficit
open Finset Packets Signal Readout Erdos677.Height

variable {m n k A B C D t : ℕ} {S : Finset (ℕ × ℕ)}

private lemma cancel {x y u v W : ℕ} (hx : 0 < x)
    (h : x * u ≡ x * v [MOD x.gcd y * W]) (h' : y * u ≡ y * v [MOD x.gcd y * W]) :
    u ≡ v [MOD W] := by
  rw [Nat.modEq_iff_dvd,Nat.cast_mul _ v,Nat.cast_mul _ u,← mul_sub,Int.natCast_dvd,
    Int.natAbs_mul,Int.natAbs_natCast] at h h'
  have hd := Nat.dvd_gcd h h'
  rw [Nat.gcd_mul_right] at hd
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left _ hx) hd

/-- t 是任一共同倍数，特别可以取最小公倍数。无需假设任何一组系数互素。 -/
theorem cross (hs : S ⊆ grid k) (ha : cost m n k A B S ∣ t) (hc : cost m n k C D S ∣ t) :
    t * (A * D) ≡ t * (B * C) [MOD Overlap.mass m n k S] := by
  have h := (product_test hs).mp ((multiply_iff hs).mp ha)
  have h' := (product_test hs).mp ((multiply_iff hs).mp hc)
  apply cancel (x := prodI m k) (y := prodI n k)
    (by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  · have hu := h.mul_right D
    have hv := h'.mul_right B
    rw [show t*B*prodI n k*D = t*D*prodI n k*B by ring] at hu
    convert hu.trans hv.symm using 1 <;> ring
  · have hu := h'.mul_right A
    have hv := h.mul_right C
    rw [show t*C*prodI m k*A = t*A*prodI m k*C by ring] at hu
    convert hu.symm.trans hv using 1 <;> ring

theorem separate (hs : S ⊆ grid k) (ht : 0 < t)
    (ha : cost m n k A B S ∣ t) (hc : cost m n k C D S ∣ t)
    (hw : t * max (A * D) (B * C) < Overlap.mass m n k S) : A * D = B * C :=
  Nat.eq_of_mul_eq_mul_left ht ((cross hs ha hc).eq_of_lt_of_lt
    ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans_lt hw)
    ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans_lt hw))

/-- 即使两组都有失败格，给定弱高度界后仍可唯一恢复小系数比值。 -/
theorem unique_ratio {c : ℕ} (hk : 0 < k)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k)) (ht : 24 * c * k ≤ m + 1)
    (ha : A ≤ 4 ^ k) (hb' : B ≤ 4 ^ k) (hc : C ≤ 4 ^ k) (hd : D ≤ 4 ^ k)
    (he : (cost m n k A B (grid k)).lcm (cost m n k C D (grid k)) ≤ c ^ k) :
    A * D = B * C := by
  apply separate (m := m) (n := n) (S := grid k) Subset.rfl
    (Nat.lcm_pos (pos Subset.rfl) (pos Subset.rfl)) (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  apply (Nat.mul_le_mul he (max_le (Nat.mul_le_mul ha hd) (Nat.mul_le_mul hb' hc))).trans_lt
  rw [← mul_pow,← mul_pow]
  apply floor_mass hk hb
  nlinarith

theorem distance (hs : S ⊆ grid k) (ha : cost m n k A B S ∣ t) (hc : cost m n k C D S ∣ t) :
    Overlap.mass m n k S ∣ t * ((↑(A * D) : ℤ) - ↑(B * C)).natAbs := by
  have hh := (cross hs ha hc).symm
  rwa [Nat.modEq_iff_dvd,Nat.cast_mul t _,Nat.cast_mul t _,← mul_sub,
    Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hh

/-- 不要求辅助系数全格通过。在任意区域上都可以用行列式的绝对值排除碰撞。 -/
theorem exclude (hs : S ⊆ grid k)
    (hne : A * Period.coef m n k ≠ B * Period.coef n m k)
    (hw : cost m n k A B S * ((↑(A * Period.coef m n k) : ℤ) - ↑(B * Period.coef n m k)).natAbs <
      Overlap.mass m n k S) : lcmInterval m k ≠ lcmInterval n k := by
  intro he
  have hd := (one_iff hs).mpr (whole hs ((Period.exact_ratio m n k).mp he))
  have hp := Int.natAbs_pos.mpr (sub_ne_zero.mpr
    (show (↑(A * Period.coef m n k) : ℤ) ≠ ↑(B * Period.coef n m k) by exact_mod_cast hne))
  apply hw.not_ge
  exact Nat.le_of_dvd (Nat.mul_pos (pos hs) hp) (distance hs dvd_rfl (hd ▸ one_dvd _ :
    cost m n k (Period.coef n m k) (Period.coef m n k) S ∣ cost m n k A B S))

/-- 以 k 为右起点的下界，弱高度界已经把两个起点限制在各自的一个周期内。 -/
def start (U : Plan k) := k + (U.right + 2*U.W - k) % U.W

theorem recover {U : Plan k} (hk : 0 < k) (ht : k ≤ 2 * U.W)
    (hm : n + k ≤ m) (hu : U.realizes m n) (hb : (m + 1) ^ k ≤ limit k U.W) :
    m = start U ∧ n = U.left := by
  have hh := short_bound hk hb
  obtain ⟨hx,hy⟩ := Plan.residues hu
  rw [Nat.mod_eq_of_lt (by omega : n < U.W)] at hy
  refine ⟨?_,hy⟩
  have he : m ≡ U.right + 2*U.W [MOD U.W] := by
    change m % U.W = (U.right + 2*U.W) % U.W
    rw [Nat.add_mul_mod_self_right,← hx,Nat.mod_mod]
  have hs := Nat.ModEq.sub (by omega : k ≤ m) (by omega : k ≤ U.right + 2*U.W) he Nat.ModEq.rfl
  change (m-k) % U.W = (U.right + 2*U.W - k) % U.W at hs
  rw [Nat.mod_eq_of_lt (by omega : m-k < U.W)] at hs
  unfold start
  rw [← hs,Nat.add_sub_of_le (by omega)]

theorem direct {U : Plan k} (hk : 0 < k) (ht : k ≤ 2 * U.W) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.realizes m n ∧ P m n ∧ (m + 1) ^ k ≤ limit k U.W) ↔
    U.left + k ≤ start U ∧ U.realizes (start U) U.left ∧ P (start U) U.left ∧
      (start U + 1) ^ k ≤ limit k U.W := by
  constructor
  · rintro ⟨m,n,hm,hu,hp,hb⟩
    obtain ⟨rfl,rfl⟩ := recover hk ht hm hu hb
    exact ⟨hm,hu,hp,hb⟩
  exact fun h ↦ ⟨_,_,h⟩

end Erdos677.Deficit
