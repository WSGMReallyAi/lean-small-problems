module

public import LeanSmallProblems.Erdos677.TransferResidue

/-!
# 共同乘积与局部斜率的整除转移

两组数对在同一模数下只差单位倍。这同时控制所有方向的线性式、
任意多个等长方向积的带权和以及它们与模数的最大公因数。
-/

@[expose] public section
namespace Erdos677.SlopeTransfer

open Finset
variable {q c e R S m D E g u v : ℤ}

/-- 从局部等式恢复另一项的可逆性。 -/
theorem unit_left (he : IsCoprime q e) (hE : IsCoprime q E)
    (hd : q ∣ c * D - e * E) : IsCoprime q D := by
  obtain ⟨w, hw⟩ := hd
  have h : c * D = e * E + w * q := by linear_combination hw
  have hc : IsCoprime q (c * D) := h.symm ▸ (he.mul_right hE).add_mul_right_right w
  exact hc.of_mul_right_right

/-- 在每个子模数上有相同的整除判据，就有相同的最大公因数。 -/
theorem gcd_of_iff {a b : ℤ} (h : ∀ t : ℤ, t ∣ q → (t ∣ a ↔ t ∣ b)) :
    Int.gcd q a = Int.gcd q b := by
  apply Int.ofNat_inj.mp
  exact Int.gcd_greatest (Int.natCast_nonneg _) (Int.gcd_dvd_left ..)
    ((h _ (Int.gcd_dvd_left ..)).mp (Int.gcd_dvd_right ..))
    (fun t ht hb => Int.dvd_coe_gcd ht ((h t ht).mpr hb))

section
variable (he : IsCoprime q e) (hR : IsCoprime q R) (hE : IsCoprime q E)
  (hcR : q ∣ c * R - m) (heS : q ∣ e * S - m) (hd : q ∣ c * D - e * E)

include he hR hE hcR heS hd

/-- 对任意子模数，真实余因子读数与局部斜率读数同时通过。 -/
theorem transfer_iff (hg : g ∣ q) : g ∣ u * R - v * S ↔ g ∣ u * D - v * E := by
  exact (TransferResidue.transfer_iff hg he hR hcR heS).trans
    (TransferResidue.transfer_iff hg he (unit_left he hE hd) hd
      (show q ∣ e * E - e * E by simp)).symm

theorem gcd_eq : Int.gcd q (u * R - v * S) = Int.gcd q (u * D - v * E) :=
  gcd_of_iff fun _ hg => transfer_iff he hR hE hcR heS hd hg

/-- 每个方向都对应同一对乘数，故任意多方向的积仍共用同一个比例。 -/
theorem prod_modEq {ι : Type*} (s : Finset ι) (a b : ι → ℤ) :
    D ^ s.card * (∏ i ∈ s, (a i * R - b i * S)) ≡
    R ^ s.card * (∏ i ∈ s, (a i * D - b i * E)) [ZMOD q] := by
  have h : q ∣ E * R - D * S :=
    (transfer_iff he hR hE hcR heS hd dvd_rfl).mpr (by ring_nf; simp)
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  apply Int.ModEq.prod
  intro i _
  apply Int.modEq_iff_dvd.mpr
  rw [show R * (a i * D - b i * E) - D * (a i * R - b i * S) =
    (-b i) * (E * R - D * S) by ring]
  exact dvd_mul_of_dvd_right h _

/-- 方向、权重、项数可任意指定，各项保持相同的总次数。 -/
theorem homogeneous_iff {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : κ → ℤ)
    (a b : κ → ι → ℤ) (hg : g ∣ q) :
    (g ∣ ∑ j ∈ t, w j * ∏ i ∈ s, (a j i * R - b j i * S)) ↔
    (g ∣ ∑ j ∈ t, w j * ∏ i ∈ s, (a j i * D - b j i * E)) := by
  have h := Int.ModEq.sum (s := t) fun j _ =>
    (prod_modEq he hR hE hcR heS hd s (a j) (b j)).mul_left (w j)
  simp_rw [mul_left_comm (w _) (D ^ s.card), mul_left_comm (w _) (R ^ s.card),
    ← Finset.mul_sum] at h
  have hD := (unit_left he hE hd).of_isCoprime_of_dvd_left hg
  have hR' := hR.of_isCoprime_of_dvd_left hg
  exact hD.pow_right.dvd_mul_left_iff.symm.trans
    ((h.of_dvd hg).dvd_iff.trans hR'.pow_right.dvd_mul_left_iff)

theorem homogeneous_gcd {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : κ → ℤ)
    (a b : κ → ι → ℤ) :
    Int.gcd q (∑ j ∈ t, w j * ∏ i ∈ s, (a j i * R - b j i * S)) =
    Int.gcd q (∑ j ∈ t, w j * ∏ i ∈ s, (a j i * D - b j i * E)) :=
  gcd_of_iff fun _ hg => homogeneous_iff he hR hE hcR heS hd s t w a b hg

end
end Erdos677.SlopeTransfer
