module

public import LeanSmallProblems.Erdos677.LeadBand

/-!
# 全表大小与两段末项之比

先比较二项式，再将任意大斜率的排除归结到一个固定的素数间距输入。
-/

@[expose] public section
namespace Erdos677.IntegerSpan
open Finset Period Erdos677.Alignment Erdos677.Alignment.Sieve
open scoped Nat

variable {x y k : ℕ}

theorem ratio (hk : 0 < k) (hxy : x ≤ y) (h : prodI y k ≤ (k - 1)! * common y x k) :
    k * (y + k) ^ k ≤ Nat.lcmUpto k * (x + k) ^ k := by
  have hb := QuotientHeights.compare (a := x) (b := y) (u := y + k) (v := x + k) k
    (fun i hi => by
      have hi' := (mem_Ioc.mp hi).2
      nlinarith [Nat.mul_le_mul_left (y-x) hi', congrArg (· * i) (Nat.sub_add_cancel hxy),
        congrArg (· * k) (Nat.sub_add_cancel hxy)])
  have hc := (JetFirst.floor hk h).trans (Nat.le_of_dvd
    (Nat.mul_pos (Nat.lcmUpto_pos k) (Nat.choose_pos (show k ≤ x + k by omega)))
    ((Nat.gcd_dvd_right _ _).trans (interval_dvd x k)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show k ≤ x + k by omega))
  calc
    _ = k * ((y + k)^k * (x + k).choose k) := by ring
    _ ≤ k * ((x + k)^k * (y + k).choose k) := Nat.mul_le_mul_left _ hb
    _ = (x + k)^k * (k * (y + k).choose k) := by ring
    _ ≤ (x + k)^k * (Nat.lcmUpto k * (x + k).choose k) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem cap (hk : 0 < k) (hxy : x ≤ y) (hl : Nat.lcmUpto k ^ 2 ≤ 8 ^ k)
    (h : prodI y k ≤ (k - 1)! * common y x k) :
    (k : ℝ) * ((y:ℝ) + k)^k ≤ (99/35 * ((x:ℝ) + k))^k := by
  have hl' : (Nat.lcmUpto k : ℝ) ^ 2 ≤ 8 ^ k := by exact_mod_cast hl
  have hb : (Nat.lcmUpto k : ℝ) ≤ (99/35)^k := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul,mul_comm k, pow_mul]
    exact hl'.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ((x:ℝ) + k)^k))
  exact_mod_cast ratio hk hxy h

lemma expBound : Real.exp (17/6) < 18 := by
  have h₁ : Real.exp 3 < (11/4)^3 := by
    rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num,Real.exp_natCast_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/6)) (Real.exp_pos (17/6)).le
  rw [← Real.exp_add,show (17:ℝ)/6 + 1/6 = 3 by norm_num] at h₂
  linarith

lemma smallFactor (hk : 2 ≤ k) (hu : k ≤ 17) :
    ((k:ℝ)/100 + 1)^k < k := by
  by_cases h₁ : k ≤ 8
  · have h₂ : (k:ℝ) ≤ 8 := by exact_mod_cast h₁
    calc
      _ ≤ ((8:ℝ)/100 + 1)^8 :=
        (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
          (pow_le_pow_right₀ (by norm_num) h₁)
      _ < 2 := by norm_num
      _ ≤ _ := by exact_mod_cast hk
  by_cases h₂ : k ≤ 14
  · have h₃ : (k:ℝ) ≤ 14 := by exact_mod_cast h₂
    calc
      _ ≤ ((14:ℝ)/100 + 1)^14 :=
        (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
          (pow_le_pow_right₀ (by norm_num) h₂)
      _ < 9 := by norm_num
      _ ≤ _ := by exact_mod_cast (show 9 ≤ k by omega)
  have h₃ : (k:ℝ) ≤ 17 := by exact_mod_cast hu
  calc
    _ ≤ ((17:ℝ)/100 + 1)^17 :=
      (pow_le_pow_left₀ (by positivity) (by linarith) k).trans (pow_le_pow_right₀ (by norm_num) hu)
    _ < 15 := by norm_num
    _ ≤ _ := by exact_mod_cast (show 15 ≤ k by omega)

theorem short (hk : 2 ≤ k) (hxy : x ≤ y) (hr : 17 * x ≤ 6 * (y + k))
    (hl : Nat.lcmUpto k ^ 2 ≤ 8 ^ k) (h : prodI y k ≤ (k - 1)! * common y x k) :
    (k ≤ 17 ∧ x ≤ 100) ∨ (y < k^2 ∧ y < 1683 * k) := by
  have hp : 0 < k := by omega
  let T : ℝ := y + (k:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have hx : (17:ℝ) * x ≤ 6 * T := by unfold T; exact_mod_cast hr
  have he := cap hp hxy hl h
  have hx' : 99/35 * (x:ℝ) ≤ T := by linarith
  have cmp : ∀ a : ℝ, 99/35 * ((x:ℝ) + k) ≤ T * a → (k:ℝ) ≤ a^k := by
    intro a ha
    have hc := he.trans (pow_le_pow_left₀ (by positivity) ha k)
    rw [mul_pow T,mul_comm (T^k)] at hc
    exact le_of_mul_le_mul_right hc (pow_pos ht k)
  by_cases hs : k ≤ 17
  · left
    refine ⟨hs,?_⟩
    by_contra! hb
    have hb' : (100:ℝ) < x := by exact_mod_cast hb
    have htk : (99:ℝ)/35 * 100 ≤ T := by linarith
    exact (smallFactor hk hs).not_ge (cmp _ (by
      nlinarith [mul_le_mul_of_nonneg_right htk (Nat.cast_nonneg (α := ℝ) k)]))
  right
  have hk' : (18:ℝ) ≤ k := by exact_mod_cast (show 18 ≤ k by omega)
  constructor
  · by_contra! hb
    have ht' : (k:ℝ)^2 ≤ T := by unfold T; exact_mod_cast (show k^2 ≤ y + k by omega)
    have ha : 99/35 * ((x:ℝ) + k) ≤ T * ((17/6)/(k:ℝ) + 1) := by
      have hk₀ : (0:ℝ) < k := by positivity
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hx' hk₀.le]
    have hc := (cmp _ ha).trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k)
    rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at hc
    exact expBound.not_ge (hk'.trans hc)
  have hh : T ≤ 99/35 * ((x:ℝ) + k) := by
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    exact (le_mul_of_one_le_left (pow_pos ht _).le (show (1:ℝ) ≤ k by linarith)).trans he
  have hu : T ≤ 1683 * (k:ℝ) := by linarith
  have hu' : y + k ≤ 1683 * k := by unfold T at hu; exact_mod_cast hu
  omega

/-- 同一高度带的素数幂输入。 -/
def gap (y k : ℕ) : Prop :=
  y ≤ k^2 → y < 1683 * k → ∃ q ∈ Ioc y (y + k), IsPrimePow q

theorem high (hk : 0 < k) (hm : x + k ≤ y) (hr : 17 * x ≤ 6 * (y + k))
    (hl : Nat.lcmUpto k ^ 2 ≤ 8 ^ k) (hg : gap y k) :
    lcmInterval y k ≠ lcmInterval x k := by
  by_cases h₁ : k = 1
  · subst k
    exact erdos_677_k_one _ _ hm
  intro he
  have hh := prod_le_of_lcmInterval_eq hk he
  rw [prod_Ioc_eq_prodI] at hh
  have ha : prodI y k ≤ (k - 1)! * common y x k := by rwa [common,he,Nat.gcd_self]
  rcases short (by omega) (by omega : x ≤ y) hr hl ha with h|h
  · exact erdos_677_k_le_30_n_le_100 k hk (by omega) x h.2 y hm he
  exact erdos_677_L1 hm (hg h.1.le h.2) he

/-- 前一篇二倍带实数估计只在实际落入二倍带时调用。 -/
def doubleInput (x y k : ℕ) : Prop :=
  2 * x ≤ y + k → y ≤ 2 * (x + k) → lcmInterval y k = lcmInterval x k →
    (k ≤ 13 ∧ y ≤ 186) ∨ (14 ≤ k ∧ y < 14 * k) ∨ (18 ≤ k ∧ y < 18 * k)

/-- 任意整数倍。三倍起甚至无须上端条件。 -/
theorem band {a : ℕ} (hk : 0 < k) (hm : x + k ≤ y)
    (hlo : a * x ≤ y + k) (hhi : y ≤ a * (x + k))
    (hl : Nat.lcmUpto k ^ 2 ≤ 8 ^ k) (hg : gap y k) (hd : doubleInput x y k) :
    lcmInterval y k ≠ lcmInterval x k := by
  by_cases h₁ : k = 1
  · subst k
    exact erdos_677_k_one _ _ hm
  by_cases hs : a ≤ 1
  · have ht := Nat.mul_le_mul_right (x + k) hs
    rw [show y = x + k by omega]
    exact erdos_677_boundary k hk x
  by_cases ha : a = 2
  · subst a
    exact LeadBand.finish (by omega) hm hlo (hd hlo hhi) (fun hb hc => hg hb (by omega))
  have hh := Nat.mul_le_mul_right x (show 3 ≤ a by omega)
  exact high hk hm (by omega) hl hg

end Erdos677.IntegerSpan
