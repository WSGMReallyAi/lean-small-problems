module

public import LeanSmallProblems.Erdos677.ReturnFirst
public import LeanSmallProblems.Erdos677.MirrorTotal
public import LeanSmallProblems.Erdos677.WindowValuation

/-!
# 沿同一覆盖类平移的整商

对每个位置保留被早段吸收的部分 g。剩余因子随平移次数一次增长。
同一素数在早段的最高幂大于跨度时，恰有一个位置的斜率是该素数的单位。
-/

@[expose] public section
namespace Erdos677.CoverFactors
open Finset MirrorCost

variable {k x y G p i j : ℕ}

def part (G y i : ℕ) := G.gcd (y + i)
def slope (G y i : ℕ) := G / part G y i
def extra (G y i : ℕ) := (y + i) / part G y i - 1
def row (G y t i : ℕ) := extra G y i + 1 + slope G y i * t
def ratio (x k y t : ℕ) := lcmInterval (y + lcmInterval x k * t) k / lcmInterval x k

lemma point (hi : i ∈ Icc 1 k) (y : ℕ) : 0 < y + i := by
  have := mem_Icc.mp hi
  omega

lemma positive (hG : 0 < G) (y i : ℕ) : 0 < part G y i :=
  Nat.gcd_pos_of_pos_left _ hG

lemma step (G y i : ℕ) : part G y i * slope G y i = G :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma start (hi : i ∈ Icc 1 k) (G y : ℕ) :
    part G y i * (extra G y i + 1) = y + i := by
  have hd : part G y i ∣ y + i := Nat.gcd_dvd_right _ _
  rw [extra, Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (point hi y) hd)
    (Nat.gcd_pos_of_pos_right _ (point hi y))), Nat.mul_div_cancel' hd]

lemma shifted (G y t : ℕ) : y + G * t ≡ y [MOD G] := by
  simp [Nat.ModEq]

lemma fixed (G y t i : ℕ) : part G (y + G * t) i = part G y i := by
  simp only [part, Nat.gcd_comm G]
  exact ((shifted G y t).add_right i).gcd_eq

lemma pieces (hd : G ∣ lcmInterval y k) :
    (Icc 1 k).lcm (part G y) = G := by
  have h := WindowValuation.carrier_eq (S := Icc 1 k) (y := (y + ·)) G
    (fun _ hi => point hi y)
  rw [MirrorTotal.interval, Nat.gcd_eq_left hd] at h
  exact h

lemma affine (hG : 0 < G) (hi : i ∈ Icc 1 k) (y t : ℕ) :
    debt (y + G * t + i) G = row G y t i := by
  have hc : (y + G * t + i).gcd G = part G y i := by
    rw [Nat.gcd_comm]
    exact fixed G y t i
  rw [debt, hc, row]
  apply Nat.div_eq_of_eq_mul_right (positive hG y i)
  rw [mul_add, start hi, ← mul_assoc, step]
  omega

theorem product (hk : 0 < k) (hd : lcmInterval x k ∣ lcmInterval y k) (t : ℕ) :
    ratio x k y t = ∏ i ∈ Icc 1 k, row (lcmInterval x k) y t i := by
  have h := ReturnClass.project hk (lcmInterval_pos x k) (shifted (lcmInterval x k) y t)
  rw [Nat.gcd_eq_right hd] at h
  apply Eq.trans _ (Finset.prod_congr (s₁ := Icc 1 k)
    (f := fun i => debt (y + lcmInterval x k * t + i) (lcmInterval x k)) rfl
    (fun _ hi => affine (lcmInterval_pos x k) hi y t))
  rw [MirrorTotal.directed, debt, h, ratio]

lemma coprime (hG : 0 < G) (hi : i ∈ Icc 1 k) (y t : ℕ) :
    (slope G y i).Coprime (row G y t i) := by
  rw [← affine hG hi, debt, Nat.gcd_comm _ G, slope, ← fixed G y t i, part]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hG)

def single (G y k p : ℕ) :=
  ∃ i ∈ Icc 1 k, ¬p ∣ slope G y i ∧ ∀ j ∈ Icc 1 k, j ≠ i → p ∣ slope G y j

lemma unit (hp : p.Prime) (hk : 0 < k) (hG : 0 < G) (hd : G ∣ lcmInterval y k) :
    ∃ i ∈ Icc 1 k, ¬p ∣ slope G y i := by
  by_contra! hn
  have h : G ∣ G / p := by
    conv_lhs => rw [← pieces hd]
    apply Finset.lcm_dvd
    intro i hi
    have h₁ := dvd_mul_of_dvd_right (hn i hi) (part G y i)
    rw [step] at h₁
    rw [Nat.dvd_div_iff_mul_dvd h₁, mul_comm, ← Nat.dvd_div_iff_mul_dvd
      (show part G y i ∣ G from Nat.gcd_dvd_left _ _)]
    exact hn i hi
  have hp' : 0 < G / p := by
    have ht := dvd_mul_of_dvd_right (hn 1 (mem_Icc.mpr ⟨le_rfl, hk⟩)) (part G y 1)
    rw [step] at ht
    exact Nat.div_pos (Nat.le_of_dvd hG ht) hp.pos
  exact (Nat.div_lt_self hG hp.one_lt).not_ge (Nat.le_of_dvd hp' h)

lemma full (hp : p.Prime) (h : ¬p ∣ slope G y i) :
    p ^ G.factorization p ∣ y + i := by
  have hv : p ^ G.factorization p ∣ part G y i * slope G y i := by
    rw [step]
    exact Nat.ordProj_dvd _ _
  exact (((hp.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_right hv).trans
    (Nat.gcd_dvd_right _ _)

theorem separated (hp : p.Prime) (hk : 0 < k) (hG : 0 < G)
    (hd : G ∣ lcmInterval y k) (hl : k ≤ p ^ G.factorization p) : single G y k p := by
  obtain ⟨i, hi, hu⟩ := unit hp hk hG hd
  refine ⟨i, hi, hu, fun j hj hn => ?_⟩
  by_contra hv
  have := mem_Icc.mp hi
  have := mem_Icc.mp hj
  have h₁ := full hp hu
  have h₂ := full hp hv
  rcases lt_or_gt_of_ne hn with h|h
  · have := Nat.le_of_dvd (show 0 < y + i - (y + j) by omega) (Nat.dvd_sub h₁ h₂)
    omega
  have := Nat.le_of_dvd (show 0 < y + j - (y + i) by omega) (Nat.dvd_sub h₂ h₁)
  omega

end Erdos677.CoverFactors
