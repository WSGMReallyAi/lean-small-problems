module

public import LeanSmallProblems.Erdos677.LogMix
public import LeanSmallProblems.Erdos677.RelayGrowth

/-!
# 对数凸包的假解在任意长度同时覆盖所有较低标号

取 x 为 L² 的充分大倍数，所有不相交覆盖都可推后。此时 G/L 与 L 互素。
每个低标号的乘积根都处于不相交范围，且逐项对数都能由实际覆盖加权得到。
-/

@[expose] public section
namespace Erdos677.LogFamily
open Finset CoverSupport LogMix ReturnFirst PascalPeak

variable {x y k G : ℕ}

lemma root (hk : 0 < k) (hy : lcmInterval y k ≤ G) :
    ∃ u : ℝ, (y : ℝ) ≤ u ∧ target G y k u := by
  let T := Period.loss y k * G
  let f := fun u : ℝ => ∏ i ∈ Icc 1 k, (u + i)
  have hf (a : ℕ) : f a = prodI a k := by
    unfold f
    rw [← points]
    push_cast
    rfl
  have hl : f y ≤ T := by
    rw [hf, ← Period.recover]
    exact_mod_cast Nat.mul_le_mul_left _ hy
  have hh : (T : ℝ) ≤ f (y + T : ℕ) := by
    rw [hf]
    exact_mod_cast (show T ≤ y + T + 1 by omega).trans
      ((Nat.le_self_pow hk.ne' _).trans (pow_le_prodI _ _))
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc
    (show (y : ℝ) ≤ ↑(y + T : ℕ) by exact_mod_cast Nat.le_add_right y T)
    hc.continuousOn (show (T : ℝ) ∈ Set.Icc _ _ from ⟨hl, hh⟩)
  exact ⟨u, hu.1, he⟩

lemma split (hk : 2 ≤ k) (hx : 2 * Nat.lcmUpto k ≤ x)
    (hm : x ≡ 0 [MOD (Nat.lcmUpto k) ^ 2]) :
    ∃ B, lcmInterval x k = Nat.lcmUpto k * B ∧ (Nat.lcmUpto k).Coprime B ∧
      x + 2 * k ≤ B := by
  let L := Nat.lcmUpto k
  have hl : 0 < L := Nat.lcmUpto_pos _
  have hl' : 2 * L ≤ x := hx
  have hp := ReturnClass.project (by omega : 0 < k) (pow_pos hl 2) hm
  obtain ⟨B, hb⟩ := Signal.base_dvd x k
  refine ⟨B, hb, ?_, ?_⟩
  · rw [hb, lcmInterval_zero_eq_lcmUpto, sq, Nat.gcd_mul_left,
      Nat.gcd_eq_left (dvd_mul_right _ _)] at hp
    exact Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_of_mul_eq_mul_left hl (hp.trans (mul_one L).symm)))
  let n := x + k
  have hn : n = x + k := rfl
  have hd : n - 1 ∣ lcmInterval x k := dvd_lcmInterval (by omega) (by omega)
  have he : n ∣ lcmInterval x k := dvd_lcmInterval (by omega) le_rfl
  have hc : (n - 1).Coprime n := by
    have ht := Nat.dvd_sub (Nat.gcd_dvd_right (n - 1) n) (Nat.gcd_dvd_left (n - 1) n)
    rw [show n - (n - 1) = 1 by omega] at ht
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ht)
  have hv := Nat.le_of_dvd (lcmInterval_pos _ _) (hc.mul_dvd_of_dvd_of_dvd hd he)
  apply Nat.le_of_mul_le_mul_left _ hl
  calc
    _ ≤ L * (2 * n) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * L * n := by ring
    _ ≤ (n - 1) * n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := hv.trans_eq hb

lemma lower_phase (hk : 0 < k) (hm : x ≡ 0 [MOD Nat.lcmUpto k])
    (hx : RelayGrowth.bound k (2 * Nat.lcmUpto k) < x)
    (ht : top y (k - 1) < budget (k - 1)) :
    ∃ u : ℝ, (↑(x + k) : ℝ) ≤ u ∧ target (lcmInterval x k) y k u := by
  let L := Nat.lcmUpto k
  let d := y % L + L
  have hl : 0 < L := Nat.lcmUpto_pos _
  have hd : k ≤ d := (Nat.le_of_dvd hl (Cross.upto hk le_rfl)).trans (Nat.le_add_left _ _)
  have hd' : d ≤ 2 * L := by have := Nat.mod_lt y hl; unfold d; omega
  have he : x + d ≡ y [MOD L] := by
    have h : d ≡ y [MOD L] := by simp [d, Nat.ModEq]
    simpa using hm.add h
  have hf := Period.periodic (k := k)
    (he.of_dvd (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le _ _)))
  have hh := Period.periodic (k := k)
    (hm.of_dvd (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le _ _)))
  have hs : Period.loss x k < Period.loss (x + d) k := by
    rw [hf, hh]
    rw [← base, top, top, Nat.sub_add_cancel hk] at ht
    by_contra! hn
    exact ht.not_ge (Nat.div_le_div_left hn (Period.loss_pos _ _))
  have hu : RelayGrowth.bound k d < x :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.add_le_add_right hd' k) 1) k)) hx
  obtain ⟨u, h, ht'⟩ := root hk (RelayGrowth.reverse hk hu hs).le
  unfold target at ht'
  rw [hf] at ht'
  exact ⟨u, le_trans (by exact_mod_cast Nat.add_le_add_left hd x) h, ht'⟩

theorem family (hk : 2 ≤ k) (N : ℕ) :
    ∃ x, N ≤ x ∧ top x (k - 1) = budget (k - 1) ∧
      (∀ z, cover x k z → 2 ^ k * lcmInterval x k < lcmInterval z k) ∧
      ∀ y, top y (k - 1) < budget (k - 1) →
        ∃ u : ℝ, (↑(x + k) : ℝ) ≤ u ∧ target (lcmInterval x k) y k u ∧ mix x k y u := by
  let L := Nat.lcmUpto k
  let T := RelayGrowth.bound k (2 * L)
  obtain ⟨x, hx, hm, hv⟩ := initial hk (pow_pos (Nat.lcmUpto_pos k) 2)
    0 (N + 2 * L + T + 1) 2 0
  have hk' : 0 < k := by omega
  have hl : 2 * Nat.lcmUpto k ≤ x := by change 2 * L ≤ x; omega
  obtain ⟨B, he, hc, hb⟩ := split hk hl hm
  have h : x ≡ 0 [MOD Nat.lcmUpto k] := hm.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  refine ⟨x, by omega, ?_, fun z hz => by simpa using hv z hz 0 (Nat.zero_le _),
    fun y hy => ?_⟩
  · rw [← base, top, top, Nat.sub_add_cancel hk', Period.periodic
      (h.of_dvd (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)))]
  obtain ⟨u, hu, ht⟩ := lower_phase hk' h (by change T < x; omega) hy
  exact ⟨u, hu, ht, realizes hk' (by omega) he hc hb hu ht⟩

lemma nonempty (hk : 3 ≤ k) : ∃ y, top y (k - 1) < budget (k - 1) := by
  obtain ⟨y, hy⟩ := ReturnLabel.unrestricted (r := k - 1) (one_dvd _)
  refine ⟨y, ?_⟩
  rw [hy, budget, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have ht : k ∣ Nat.lcmUpto k := Cross.upto (by omega) le_rfl
  have he := Nat.mul_div_cancel' ht
  have hl : k < Nat.lcmUpto k := by
    apply (Nat.le_of_dvd (Nat.lcmUpto_pos _) ht).lt_of_ne
    intro hh
    have hd := Cross.upto (by omega : 0 < k - 1) (Nat.sub_le k 1)
    rw [← hh] at hd
    have hv := Nat.dvd_sub hd (dvd_refl (k - 1))
    rw [show k - (k - 1) = 1 by omega] at hv
    have := Nat.dvd_one.mp hv
    omega
  exact lt_of_mul_lt_mul_left' (by rw [mul_one, he]; exact hl)

/-- 对数的每个坐标可同时达到目标，倒数的两个总量却被同一直线严格分开。 -/
theorem clash (hk : 3 ≤ k) (N : ℕ) :
    ∃ x y : ℕ, N ≤ x ∧ top y (k - 1) < top x (k - 1) ∧
      ∃ u : ℝ, (↑(x + k) : ℝ) ≤ u ∧ target (lcmInterval x k) y k u ∧ mix x k y u ∧
        ∀ z, Period.loss z k = Period.loss y k →
          (k : ℝ) * lcmInterval x k < line (lcmInterval x k) z k u := by
  obtain ⟨x, hx, he, hs, hv⟩ := family (by omega : 2 ≤ k) N
  obtain ⟨y, hy⟩ := nonempty hk
  obtain ⟨u, hu, ht, hm⟩ := hv y hy
  refine ⟨x, y, hx, hy.trans_eq he.symm, u, hu, ht, hm, fun z hz => ?_⟩
  have ht' : target (lcmInterval x k) z k u := by rwa [target, hz]
  have h₀ : 0 ≤ u := le_trans (by positivity) hu
  apply (support h₀ ht').1.lt_of_ne
  intro hh
  obtain ⟨a, ha, hl, _⟩ := contact (by omega) h₀ ht' hh.symm
  rw [ha] at hu
  have h := hs a ⟨by exact_mod_cast hu, hl.symm.dvd⟩
  exact ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ k)).trans_lt h).ne hl.symm

end Erdos677.LogFamily
