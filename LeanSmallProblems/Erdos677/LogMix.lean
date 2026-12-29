module

public import LeanSmallProblems.Erdos677.CoverSupport

/-!
# 把真实覆盖的逐项公因数取对数后再取凸包

在 G = L B、L = lcm(1,…,k)、B 与 L 互素的情形下，
可把 B 放到任一位置，其他各处对小素数的读数保持不变。
-/

@[expose] public section
namespace Erdos677.LogMix
open Finset CoverFactors CoverSupport ReturnFirst

variable {x y B k : ℕ} {u : ℝ}

lemma small_product (y k : ℕ) :
    ∏ i ∈ Icc 1 k, part (Nat.lcmUpto k) y i = Period.loss y k * Nat.lcmUpto k := by
  have h := clipped 0 y k
  rwa [lcmInterval_zero_eq_lcmUpto, Nat.gcd_eq_right (Signal.base_dvd _ _)] at h

theorem vertex (he : lcmInterval x k = Nat.lcmUpto k * B)
    (hc : (Nat.lcmUpto k).Coprime B) (hb : x + 2 * k ≤ B) (y : ℕ)
    {j : ℕ} (hj : j ∈ Icc 1 k) :
    ∃ z, cover x k z ∧ z < lcmInterval x k ∧ z ≡ y [MOD Nat.lcmUpto k] ∧
      ∀ i ∈ Icc 1 k, part (lcmInterval x k) z i =
        part (Nat.lcmUpto k) y i * (if i = j then B else 1) := by
  have := mem_Icc.mp hj
  have hp : 0 < B := by omega
  let z := (Nat.chineseRemainder hc y (B - j)).val
  have hm : z ≡ y [MOD Nat.lcmUpto k] := (Nat.chineseRemainder hc y (B - j)).property.1
  have hn : z ≡ B - j [MOD B] := (Nat.chineseRemainder hc y (B - j)).property.2
  have hd : B ∣ z + j :=
    ((hn.add_right j).dvd_iff dvd_rfl).mpr (by rw [Nat.sub_add_cancel (by omega : j ≤ B)])
  have ht := Nat.le_of_dvd (point hj z) hd
  have hz : z < lcmInterval x k := he ▸
    Nat.chineseRemainder_lt_mul hc y (B - j) (Nat.lcmUpto_pos _).ne' hp.ne'
  have hv : B ∣ lcmInterval z k := hd.trans (dvd_lcmInterval (by omega) (by omega))
  refine ⟨z, ⟨by omega, he.dvd.trans
    (hc.mul_dvd_of_dvd_of_dvd (Signal.base_dvd _ _) hv)⟩, hz, hm, fun i hi => ?_⟩
  rw [part, he, Nat.gcd_comm, hc.gcd_mul, (hm.add_right i).gcd_eq,
    Nat.gcd_comm (y + i), part]
  by_cases hij : i = j
  · simp [hij, Nat.gcd_eq_right hd]
  rw [ite_eq_right hij]
  have := mem_Icc.mp hi
  have hu : (z + i).gcd B ∣ Nat.lcmUpto k := by
    have h₁ := Nat.gcd_dvd_left (z + i) B
    have h₂ := (Nat.gcd_dvd_right (z + i) B).trans hd
    rcases lt_or_gt_of_ne hij with h|h
    · exact (Nat.dvd_sub h₂ h₁).trans (Cross.upto (by omega) (by omega))
    exact (Nat.dvd_sub h₁ h₂).trans (Cross.upto (by omega) (by omega))
  rw [Nat.dvd_one.mp ((Nat.dvd_gcd hu (Nat.gcd_dvd_right _ _)).trans hc.gcd_eq_one.dvd)]

def mix (x k y : ℕ) (u : ℝ) :=
  ∃ (z : ℕ → ℕ) (w : ℕ → ℝ),
    (∀ j ∈ Icc 1 k, cover x k (z j) ∧ z j < lcmInterval x k ∧
      z j ≡ y [MOD Nat.lcmUpto k] ∧ 0 < w j) ∧
    (∑ j ∈ Icc 1 k, w j) = 1 ∧
    ∀ i ∈ Icc 1 k, (∑ j ∈ Icc 1 k,
      w j * Real.log (part (lcmInterval x k) (z j) i)) = Real.log (u + i)

theorem realizes (hk : 0 < k) (hx : Nat.lcmUpto k ≤ x)
    (he : lcmInterval x k = Nat.lcmUpto k * B)
    (hc : (Nat.lcmUpto k).Coprime B) (hb : x + 2 * k ≤ B)
    (hu : (↑(x + k) : ℝ) ≤ u) (ht : target (lcmInterval x k) y k u) : mix x k y u := by
  let L := Nat.lcmUpto k
  let c := fun i => (part L y i : ℝ)
  let b := Real.log B
  let w := fun i : ℕ => (Real.log (u + i) - Real.log (c i)) / b
  have hl : 0 < L := Nat.lcmUpto_pos _
  have hh : 1 < B := by omega
  have hp : 0 < b := Real.log_pos (by exact_mod_cast hh)
  have hd : (0 : ℝ) < B := by positivity
  have hv (i : ℕ) : 0 < c i := by unfold c; exact_mod_cast positive hl y i
  have hg (i : ℕ) (hi : i ∈ Icc 1 k) : c i < u + i := by
    have hc' : c i ≤ u := le_trans (b := (↑(x + k) : ℝ)) (by
      unfold c
      exact_mod_cast (Nat.gcd_le_left (y + i) hl).trans (hx.trans (Nat.le_add_right _ _))) hu
    exact hc'.trans_lt (lt_add_of_pos_right _ (by exact_mod_cast (mem_Icc.mp hi).1))
  have hw (i : ℕ) (hi : i ∈ Icc 1 k) : 0 < w i :=
    div_pos (sub_pos.mpr (Real.log_lt_log (hv i) (hg i hi))) hp
  have hw' : ∑ i ∈ Icc 1 k, w i = 1 := by
    have he' : ∏ i ∈ Icc 1 k, (u + i) = (∏ i ∈ Icc 1 k, c i) * B := by
      unfold c L
      rw [show ∏ i ∈ Icc 1 k, (u + i) = _ from ht, he, ← Nat.cast_prod, small_product,
        ← Nat.cast_mul, mul_assoc]
    have h₁ := Real.log_prod (s := Icc 1 k) (f := fun i : ℕ => u + i)
      (fun i hi => ((hv i).trans (hg i hi)).ne')
    have h₂ := Real.log_prod (s := Icc 1 k) (f := c) (fun i _ => (hv i).ne')
    rw [he', Real.log_mul (prod_pos (fun i _ => hv i)).ne' hd.ne', h₂] at h₁
    unfold w
    rw [← sum_div, sum_sub_distrib, ← h₁, add_sub_cancel_left, div_self hp.ne']
  choose! z hz using fun j hj => vertex he hc hb y (j := j) hj
  refine ⟨z, w, fun j hj => ⟨(hz j hj).1, (hz j hj).2.1, (hz j hj).2.2.1, hw j hj⟩,
    hw', fun i hi => ?_⟩
  have hh' (j : ℕ) (hj : j ∈ Icc 1 k) :
      w j * Real.log (part (lcmInterval x k) (z j) i) =
        w j * Real.log (c i) + if i = j then w j * b else 0 := by
    rw [(hz j hj).2.2.2 i hi, Nat.cast_mul]
    split
    · rw [Real.log_mul (hv i).ne' hd.ne', mul_add]
    simp [c, L]
  rw [sum_congr rfl hh', sum_add_distrib, ← sum_mul, hw', one_mul, sum_ite_eq, ite_eq_left hi]
  unfold w
  rw [div_mul_cancel₀ _ hp.ne']
  ring

end Erdos677.LogMix
