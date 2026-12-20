module

public import LeanSmallProblems.Erdos677.Margins

/-!
# 固定左段时的周期与高度障碍

所有区域同余和等势割读数可以一同保留到任意高处。
-/

@[expose] public section
namespace Erdos677.Shadow
open Finset Packets Period Readout Signal
open scoped Nat

variable {m m' n k : ℕ}

lemma block_prod (n k : ℕ) : lcmInterval n k ∣ prodI n k := by
  rw [← prod_Ioc_eq_prodI]
  exact lcmInterval_dvd_prod _ _

lemma shifted {b : ℕ} (h : m ≡ m' [MOD b]) (k : ℕ) :
    prodI m k ≡ prodI m' k [MOD b] := by
  induction k with
  | zero => exact Nat.ModEq.refl _
  | succ k ih => simpa only [prodI] using ((h.add_right k).add_right 1).mul ih

lemma base (h : m ≡ m' [MOD prodI n k ^ 2]) : m ≡ m' [MOD lcmInterval n k] :=
  h.of_dvd ((block_prod n k).trans (by rw [sq]; exact dvd_mul_right _ _))

theorem cells (h : m ≡ m' [MOD prodI n k ^ 2]) (z) (hz : z ∈ grid k) :
    cell m n z = cell m' n z := by
  have := mem_Ioc.mp (mem_product.mp hz).2
  have hd : n + z.2 ∣ lcmInterval n k := dvd_lcmInterval (by omega) (by omega)
  exact (((base h).of_dvd hd).add_right z.1).gcd_eq

theorem low (h : m ≡ m' [MOD prodI n k ^ 2]) :
    loss m k = loss m' k ∧ ∀ I, MatrixLaw.small m k I = MatrixLaw.small m' k I := by
  have hu := (base h).of_dvd (base_dvd n k)
  constructor
  · apply periodic
    apply hu.of_dvd
    rw [← lcmInterval_zero_eq_lcmUpto,← lcmInterval_zero_eq_lcmUpto]
    exact prefix_dvd (Nat.sub_le k 1) dvd_rfl
  · exact fun I ↦ prod_congr rfl fun i _ ↦ (hu.add_right i).gcd_eq

theorem same_mass (h : m ≡ m' [MOD prodI n k ^ 2]) {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k) :
    Overlap.mass m n k S = Overlap.mass m' n k S :=
  prod_congr rfl fun z hz ↦ by rw [packet,packet,cells h z (hs hz)]

theorem same_test (h : m ≡ m' [MOD prodI n k ^ 2]) {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (A B : ℕ) : fits m n k S A B ↔ fits m' n k S A B := by
  have hp := shifted h k
  have hg := (hp.of_dvd (show prodI n k ∣ prodI n k ^ 2 by rw [sq]; exact dvd_mul_right _ _)).gcd_eq
  have hw : Overlap.mass m n k S ∣ prodI n k := by
    apply dvd_trans _ (block_prod n k)
    apply product_dvd le_rfl hs
    intro z hz
    have := mem_Ioc.mp (mem_product.mp (hs hz)).2
    exact (packet_dvd _ _ _ _).trans ((Nat.gcd_dvd_right _ _).trans
      (dvd_lcmInterval (by omega) (by omega)))
  have hm := (hp.mul_left A).of_dvd (by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right (prodI m k) _) hw :
      (prodI m k).gcd (prodI n k) * Overlap.mass m n k S ∣ prodI n k ^ 2)
  rw [product_test hs,product_test hs,← hg,← same_mass h hs]
  exact ⟨fun e ↦ hm.symm.trans e,fun e ↦ hm.trans e⟩

/-- 可以保持局部观测而把右段移动到超过任意高度，并破坏全局必要条件。 -/
theorem escape (m n : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ m', N ≤ m' ∧ n + k ≤ m' ∧ m ≡ m' [MOD prodI n k ^ 2] ∧
      ¬ large m' n k ∧ lcmInterval m' k ≠ lcmInterval n k := by
  let R := (k - 1)! * Overlap.mass m n k (grid k) * Nat.lcmUpto k
  let t := N + (n + k) + R
  let b := prodI n k ^ 2
  let m' := m + b * t
  have hp : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have ht : t ≤ m' := (Nat.le_mul_of_pos_left t (pow_pos hp 2)).trans (Nat.le_add_left _ _)
  have h : m ≡ m' [MOD b] := by
    simp [m']
  have hl : ¬ large m' n k := by
    unfold large Signal.total
    rw [← same_mass h Subset.rfl]
    have h₁ := (Nat.le_self_pow hk.ne' (m'+1)).trans (pow_le_prodI m' k)
    exact not_le.mpr (lt_of_lt_of_le (show R < m'+1 by unfold t at ht; omega) h₁)
  unfold t at ht
  exact ⟨m',by omega,by omega,h,hl,fun e ↦ hl (large_of_eq hk e)⟩

/-- 对单格保留任意截断读数。只要右边原始坐标除以 u 后为模 u 的单位，
其余约分因子就不会改变读数。 -/
theorem prescribe {u s A B : ℕ} {z : ℕ × ℕ} {x y : ℤ}
    (hu : 0 < u) (hs : s ∣ u)
    (hx : (raw m n k z).1 = (u : ℤ) * x) (hy : (raw m n k z).2 = (u : ℤ) * y)
    (hc : u.Coprime y.natAbs)
    (he : (A : ℤ) * x - B * y ≡ s [ZMOD (u : ℤ)]) :
    u.gcd (eval A B (point m n k z)).natAbs = s := by
  let R := raw m n k z
  let P := point m n k z
  let g := R.1.gcd R.2
  have hd : u ∣ g := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
  obtain ⟨r,hr⟩ := hd
  have eq₁ : (g : ℤ) * P.1 = R.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have eq₂ : (g : ℤ) * P.2 = R.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have h₀ : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  have hr₁ : (r : ℤ) * P.1 = x := by
    apply mul_left_cancel₀ h₀
    rw [← mul_assoc,← Nat.cast_mul,← hr,eq₁]
    exact hx
  have hr₂ : (r : ℤ) * P.2 = y := by
    apply mul_left_cancel₀ h₀
    rw [← mul_assoc,← Nat.cast_mul,← hr,eq₂]
    exact hy
  have cp : u.Coprime r := hc.of_dvd_right (by rw [← hr₂,Int.natAbs_mul,Int.natAbs_natCast]
                                               exact dvd_mul_right _ _)
  have hmul : (r : ℤ) * eval A B P = (A : ℤ) * x - B * y := by
    rw [eval,mul_sub,mul_left_comm (r : ℤ),hr₁,mul_left_comm (r : ℤ),hr₂]
  rw [← hmul] at he
  have helper {a b : ℤ} (h : a ≡ b [ZMOD (u : ℤ)]) :
      u.gcd a.natAbs ∣ u.gcd b.natAbs := by
    have hd' := Nat.gcd_dvd_left u a.natAbs
    exact Nat.dvd_gcd hd' (Int.natCast_dvd.mp ((dvd_sub_left
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))).mp
        ((Int.natCast_dvd_natCast.mpr hd').trans h.dvd)))
  have hh := Nat.dvd_antisymm (helper he) (helper he.symm)
  rw [Int.natAbs_natCast,Nat.gcd_eq_right hs,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.gcd_comm,cp.symm.gcd_mul_left_cancel,Nat.gcd_comm] at hh
  exact hh

end Erdos677.Shadow
