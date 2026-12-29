module

public import LeanSmallProblems.Erdos677.DemandNarrow

/-!
# 在指定相位和短带中逐行实现一种给定的因子分配
-/

@[expose] public section
namespace Erdos677.DemandRoute
open Finset QuotaWindow DemandOpt DemandMix SpectrumMirror

def low (k t : ℕ) := ∏ i ∈ Ioc 0 k, (t + i).gcd (Nat.lcmUpto k)
def high (k t : ℕ) := ∏ i ∈ Ioc 0 k, QuotaAxis.value k i t
def near (k t B x : ℕ) := t ≤ x ∧ x < t + B ∧ x ≡ t [MOD Nat.lcmUpto k]

variable {k d i t B v x : ℕ} {P : ℕ → Prop}

theorem split (k t : ℕ) : mass k t = low k t * high k t := by
  rw [mass,low,high,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

lemma base_dvd (hd : k ≤ d) (hi : i ∈ Ioc 0 k) : Nat.lcmUpto k ∣ block d k i := by
  have := mem_Ioc.mp hi
  rw [block,show d + 1 - i = d - i + 1 by omega,show d + k - i = d - i + k by omega,
    SpectrumBlock.convert]
  exact Signal.base_dvd _ _

lemma low_dvd (hd : k ≤ d) (hi : i ∈ Ioc 0 k) (he : x ≡ t [MOD Nat.lcmUpto k]) :
    (t + i).gcd (Nat.lcmUpto k) ∣ price k d i x := by
  rw [← (he.add_right i).gcd_eq]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (base_dvd hd hi))

theorem all_low (hd : k ≤ d) (he : ∀ x, P x → x ≡ t [MOD Nat.lcmUpto k])
    (f : ℕ → ℕ) (hf : ∀ i ∈ Ioc 0 k, P (f i)) :
    low k t ∣ ∏ i ∈ Ioc 0 k, price k d i (f i) :=
  prod_dvd_prod_of_dvd _ _ fun _ hi => low_dvd hd hi (he _ (hf _ hi))

lemma crt (hc : (Nat.lcmUpto k).Coprime v) (hv : 0 < v)
    (hb : Nat.lcmUpto k * v ≤ B) (t i : ℕ) :
    ∃ x, near k t B x ∧ v ∣ x + i := by
  obtain ⟨z,hz,ha⟩ := Nat.chineseRemainder hc 0 (v - (t + i) % v)
  let w := z % (Nat.lcmUpto k * v)
  have hw : w ≡ z [MOD Nat.lcmUpto k * v] := Nat.mod_mod _ _
  have hl : w < B := (Nat.mod_lt _ (Nat.mul_pos (Nat.lcmUpto_pos _) hv)).trans_le hb
  have hs := ((hw.of_dvd (dvd_mul_right _ _)).trans hz).add_right t
  rw [zero_add] at hs
  refine ⟨w + t,⟨by omega,by omega,hs⟩,?_⟩
  rw [add_assoc]
  exact QuotaBand.neg _ _ _ hv ((hw.of_dvd (dvd_mul_left _ _)).trans ha)

theorem assign (hd : k ≤ d) (he : ∀ x, near k t B x → P x)
    (a : ℕ → ℕ) (ha : ∀ i ∈ Ioc 0 k, 0 < a i ∧ (Nat.lcmUpto k).Coprime (a i) ∧
      a i ∣ block d k i ∧ Nat.lcmUpto k * a i ≤ B) :
    feasible k d P (low k t * volume k a) := by
  choose! f hf hw using fun i hi => crt (ha i hi).2.1 (ha i hi).1 (ha i hi).2.2.2 t i
  refine ⟨f,fun i hi => he _ (hf i hi),?_⟩
  rw [low,volume,← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro i hi
  have hc := (ha i hi).2.1.coprime_dvd_left (Nat.gcd_dvd_right (t + i) _)
  exact hc.mul_dvd_of_dvd_of_dvd (low_dvd hd hi (hf i hi).2.2)
    (Nat.dvd_gcd (hw i hi) (ha i hi).2.2.1)

end Erdos677.DemandRoute
