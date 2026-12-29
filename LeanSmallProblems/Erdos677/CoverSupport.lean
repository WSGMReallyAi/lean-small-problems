module

public import LeanSmallProblems.Erdos677.FirstJoint

/-!
# 所有相位共用的支撑直线

给定早段最小公倍数 G 和损耗，在正实数上只解一次乘积方程。
任意相位的斜率总和及其下标一次矩都在同一闭半平面。
等号自动给出真实覆盖、整数起点和全部连续位置。
-/

@[expose] public section
namespace Erdos677.CoverSupport
open Finset CoverFactors CoverTrace

variable {k x y G : ℕ} {u : ℝ}

def moment (G y k : ℕ) := ∑ i ∈ Icc 1 k, i * slope G y i

def line (G y k : ℕ) (u : ℝ) := u * width G y k + moment G y k

def target (G y k : ℕ) (u : ℝ) :=
  ∏ i ∈ Icc 1 k, (u + i) = ((Period.loss y k * G : ℕ) : ℝ)

lemma points (y k : ℕ) : ∏ i ∈ Icc 1 k, (y + i) = prodI y k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    have he : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, prod_insert (by simp), ih, prodI, add_assoc]

theorem clipped (x y k : ℕ) :
    ∏ i ∈ Icc 1 k, part (lcmInterval x k) y i =
      Period.loss y k * (lcmInterval y k).gcd (lcmInterval x k) := by
  let G := lcmInterval x k
  have hG : 0 < G := lcmInterval_pos _ _
  have hp := Nat.gcd_pos_of_pos_right (lcmInterval y k) hG
  have hu := Nat.div_pos (Nat.le_of_dvd (lcmInterval_pos y k)
    (Nat.gcd_dvd_left (lcmInterval y k) G)) hp
  apply Nat.eq_of_mul_eq_mul_right hu
  rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Period.recover, ← points,
    show lcmInterval y k / (lcmInterval y k).gcd G =
      ∏ i ∈ Icc 1 k, MirrorCost.debt (y + i) G from (MirrorTotal.directed y x k).symm,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change G.gcd (y + i) * ((y + i) / (y + i).gcd G) = _
  rw [Nat.gcd_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

lemma mean {f : ℕ → ℝ} (hf : ∀ i ∈ Icc 1 k, 0 < f i)
    (hp : 1 ≤ ∏ i ∈ Icc 1 k, f i) :
    (∑ i ∈ Icc 1 k, f i) ≤ k → ∀ i ∈ Icc 1 k, f i = 1 := by
  have ht := Real.log_nonneg hp
  rw [Real.log_prod (fun i hi => (hf i hi).ne')] at ht
  intro hs i hi
  by_contra hn
  have hl : ∑ j ∈ Icc 1 k, Real.log (f j) < ∑ j ∈ Icc 1 k, (f j - 1) :=
    sum_lt_sum (fun j hj => Real.log_le_sub_one_of_pos (hf j hj))
      ⟨i, hi, Real.log_lt_sub_one_of_pos (hf i hi) hn⟩
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hl
  linarith

lemma evaluate (hG : 0 < G) (y k : ℕ) (u : ℝ) :
    line G y k u = (∑ i ∈ Icc 1 k, (u + i) / part G y i) * G := by
  simp only [line, width, moment, Nat.cast_sum, Nat.cast_mul, mul_sum, ← sum_add_distrib, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← add_mul]
  have he : (part G y i : ℝ) * slope G y i = G := by exact_mod_cast step G y i
  have hv : (0 : ℝ) < part G y i := by exact_mod_cast positive hG y i
  conv_rhs => rw [← he]
  field_simp

/-- 不必预设 G 整除当前相位的最小公倍数。 -/
theorem support (hu : 0 ≤ u) (ht : target (lcmInterval x k) y k u) :
    (k : ℝ) * lcmInterval x k ≤ line (lcmInterval x k) y k u ∧
    (line (lcmInterval x k) y k u = (k : ℝ) * lcmInterval x k →
      lcmInterval x k ∣ lcmInterval y k ∧
      ∀ i ∈ Icc 1 k, (part (lcmInterval x k) y i : ℝ) = u + i) := by
  let G := lcmInterval x k
  let f := fun i : ℕ => (u + i) / part G y i
  have hG : 0 < G := lcmInterval_pos _ _
  have hg : (0 : ℝ) < G := by exact_mod_cast hG
  have hh (i : ℕ) : (0 : ℝ) < part G y i := by exact_mod_cast positive hG y i
  have hf (i : ℕ) (hi : i ∈ Icc 1 k) : 0 < f i :=
    div_pos (add_pos_of_nonneg_of_pos hu (by exact_mod_cast (mem_Icc.mp hi).1)) (hh i)
  have hv : ∏ i ∈ Icc 1 k, f i =
      (((Period.loss y k * G : ℕ) : ℝ) /
        ((Period.loss y k * (lcmInterval y k).gcd G : ℕ) : ℝ)) := by
    unfold f G
    rw [prod_div_distrib, ← Nat.cast_prod, clipped, show ∏ i ∈ Icc 1 k, (u + i) = _ from ht]
  have hb : (0 : ℝ) < ((Period.loss y k * (lcmInterval y k).gcd G : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Period.loss_pos _ _) (Nat.gcd_pos_of_pos_right _ hG)
  have hp : 1 ≤ ∏ i ∈ Icc 1 k, f i := by
    rw [hv, le_div_iff₀ hb, one_mul]
    exact_mod_cast Nat.mul_le_mul_left (Period.loss y k) (Nat.gcd_le_right _ hG)
  rw [evaluate hG]
  have hm : (∑ i ∈ Icc 1 k, f i) ≤ k → (∑ i ∈ Icc 1 k, f i) = k := by
    intro h
    rw [sum_congr rfl (mean hf hp h), sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Icc, Nat.add_sub_cancel]
  refine ⟨mul_le_mul_of_nonneg_right (le_of_not_gt (fun h => h.ne (hm h.le))) hg.le, ?_⟩
  intro he
  have hs : ∑ i ∈ Icc 1 k, f i = k := mul_right_cancel₀ hg.ne' he
  have hz := mean hf hp hs.le
  have hw : ∏ i ∈ Icc 1 k, f i = 1 := prod_eq_one hz
  rw [hv, div_eq_one_iff_eq hb.ne'] at hw
  have hl : Period.loss y k * G = Period.loss y k * (lcmInterval y k).gcd G := by
    exact_mod_cast hw
  exact ⟨Nat.gcd_eq_right_iff_dvd.mp (Nat.eq_of_mul_eq_mul_left
    (Period.loss_pos _ _) hl).symm, fun i hi => ((div_eq_one_iff_eq (hh i).ne').mp (hz i hi)).symm⟩

theorem contact (hk : 0 < k) (hu : 0 ≤ u) (ht : target (lcmInterval x k) y k u)
    (he : line (lcmInterval x k) y k u = (k : ℝ) * lcmInterval x k) :
    ∃ z : ℕ, u = z ∧ lcmInterval z k = lcmInterval x k ∧
      z = y % lcmInterval x k := by
  obtain ⟨hd, hv⟩ := (support hu ht).2 he
  let G := lcmInterval x k
  let z := part G y 1 - 1
  have hG : 0 < G := lcmInterval_pos _ _
  have hz : u = z := by
    have hj := hv 1 (mem_Icc.mpr ⟨le_rfl, hk⟩)
    unfold z G
    rw [Nat.cast_sub (positive (lcmInterval_pos x k) y 1), Nat.cast_one, hj, Nat.cast_one]
    ring
  have hf (i : ℕ) (hi : i ∈ Icc 1 k) : part G y i = z + i := by
    have hj := hv i hi
    rw [hz, ← Nat.cast_add] at hj
    exact_mod_cast hj
  have hl : lcmInterval z k = G := by
    rw [← MirrorTotal.interval, ← show (Icc 1 k).lcm (part G y) = G from pieces hd]
    exact Finset.lcm_congr rfl fun i hi => (hf i hi).symm
  have hl' : z < G := by
    have hh := Nat.le_of_dvd hG (show part G y 1 ∣ G from Nat.gcd_dvd_left _ _)
    have := positive hG y 1
    unfold z
    omega
  have ha : z ≤ y := by
    have hh := Nat.le_of_dvd (Nat.succ_pos y)
      (show part G y 1 ∣ y + 1 from Nat.gcd_dvd_right _ _)
    unfold z
    omega
  have hb : G ∣ y - z := by
    conv_lhs => rw [← hl, ← MirrorTotal.interval]
    apply Finset.lcm_dvd
    intro i hi
    have hh : z + i ∣ y + i := (hf i hi).symm.dvd.trans (Nat.gcd_dvd_right _ _)
    have hh' := Nat.dvd_sub hh (dvd_refl (z + i))
    rwa [show y + i - (z + i) = y - z by omega] at hh'
  exact ⟨z, hz, hl, (Nat.mod_eq_of_lt hl').symm.trans ((Nat.modEq_iff_dvd' ha).mpr hb)⟩

theorem sharp (he : lcmInterval y k = G) :
    target G y k y ∧ line G y k y = (k : ℝ) * G := by
  have hG : 0 < G := he ▸ lcmInterval_pos _ _
  constructor
  · unfold target
    rw [← he, Period.recover, ← points]
    push_cast
    rfl
  rw [evaluate hG]
  have h (i : ℕ) (hi : i ∈ Icc 1 k) : ((y : ℝ) + i) / part G y i = 1 := by
    have := mem_Icc.mp hi
    have hd : y + i ∣ G := (dvd_lcmInterval (by omega : y < y + i)
      (by omega : y + i ≤ y + k)).trans he.dvd
    rw [part, Nat.gcd_eq_right hd, ← Nat.cast_add]
    exact div_self (by exact_mod_cast (point hi y).ne')
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]

/-- 严格性对所有相位成立等价于原题。不必指定哪个相位的完整覆盖最早。 -/
theorem strict_iff :
    StatementFC ↔ ∀ x k : ℕ, 0 < k → ∀ y : ℕ, ∀ u : ℝ, (↑(x + k) : ℝ) ≤ u →
      target (lcmInterval x k) y k u →
      (k : ℝ) * lcmInterval x k < line (lcmInterval x k) y k u := by
  constructor
  · intro hs x k hk y u hu ht
    have hv : 0 ≤ u := le_trans (by positivity) hu
    apply (support hv ht).1.lt_of_ne
    intro he
    obtain ⟨z, hz, hl, _⟩ := contact hk hv ht he.symm
    rw [hz] at hu
    exact hs z x k hk (by exact_mod_cast hu) hl
  intro hs y x k hk hy he
  obtain ⟨ht, hl⟩ := sharp he
  exact (hs x k hk y y (by exact_mod_cast hy) ht).ne hl.symm

end Erdos677.CoverSupport
