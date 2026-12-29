module

public import LeanSmallProblems.Erdos677.OrderLimit
public import LeanSmallProblems.Erdos677.Escape
public import LeanSmallProblems.Erdos677.SieveHeight

/-!
# 全部有理倍带的共同高度参数

只使用全表大小，允许扩大到两个闭区间刚好相接。分母有界时分子不限。
-/

@[expose] public section
namespace Erdos677.RationalHeight
open OrderLoss Erdos677.Alignment
open scoped Nat

variable {x y k a b D T : ℕ}

def band (x y k a b : ℕ) : Prop := a * x ≤ b * (y + k) ∧ b * y ≤ a * (x + k)

def cap (b : ℕ) := 4 ^ (6 * b + 1)

/-- 任取正有理数的闭带。上界中的次数由同一对系数给出。 -/
theorem width (hk : 2 ≤ k) (hm : x + k ≤ y) (hs : budget x y k)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hw : band x y k a b)
    (ht : rate a b ≤ T) : y + 1 ≤ k * 4 ^ T := by
  let r := Alignment.count y x k a b
  have hh : spans y x k a b (T * k) := by
    have hl : a + b ≤ T := by unfold rate at ht; omega
    obtain ⟨h₁,h₂⟩ := hw
    constructor <;> nlinarith [Nat.mul_le_mul_right k hl]
  obtain ⟨hl,hb',hh'⟩ := window hk hm hb ha ht (show r = _ from rfl) hh
  have hsize := LeadBand.size ha hb hc rfl hb' hh' hs
  have hf : (k - 1)! ≤ k ^ (k - r) * r ! := by
    have hu := Nat.ascFactorial_le_pow_add r (k - r)
    have ht' := Nat.factorial_mul_ascFactorial r (k - r)
    rw [Nat.add_sub_of_le hl.le] at hu ht'
    apply (Nat.factorial_le (Nat.sub_le k 1)).trans
    rw [← ht', mul_comm _ (r !)]
    exact Nat.mul_le_mul_left _ hu
  have hpow : (y + 1) ^ (k - r) ≤ (k * 4 ^ T) ^ (k - r) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos r)
    calc
      _ ≤ (y + 1) ^ (k - r) * a ^ r * r ! :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos ha r))
      _ ≤ _ := hsize
      _ ≤ k ^ (k - r) * r ! * 4 ^ (T * (k - r)) :=
        Nat.mul_le_mul hf (lcmUpto_le_four_pow _)
      _ = _ := by rw [mul_pow, pow_mul]; ring
  exact (Nat.pow_le_pow_iff_left (by omega : k - r ≠ 0)).mp hpow

theorem ratio (hk : 0 < k) (hm : x + k ≤ y) (hs : budget x y k) :
    y + k ≤ 4 * (x + k) := by
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  rw [mul_pow]
  exact (Nat.le_mul_of_pos_left _ hk).trans ((IntegerSpan.ratio hk
    (by omega : x ≤ y) hs).trans (Nat.mul_le_mul_right _ (lcmUpto_le_four_pow k)))

lemma reduce (ha : 0 < a) (hb : 0 < b) (hw : band x y k a b) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ a ∧ v ≤ b ∧ u.Coprime v ∧ band x y k u v := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  refine ⟨a / a.gcd b,b / a.gcd b,Nat.div_pos (Nat.gcd_le_left _ ha) hg,
    Nat.div_pos (Nat.gcd_le_right _ hb) hg,Nat.div_le_self _ _, Nat.div_le_self _ _,
    Nat.coprime_div_gcd_div_gcd hg,?_⟩
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hg <;>
    rw [← mul_assoc,← mul_assoc,h₁,h₂]
  · exact hw.1
  exact hw.2

theorem height (hk : 2 ≤ k) (hm : x + k ≤ y) (hs : budget x y k)
    (ha : 0 < a) (hb : 0 < b) (hd : b ≤ D) (hw : band x y k a b) : y < k * cap D := by
  by_cases h : y < 19 * k
  · have hu : 19 ≤ cap D := by
      exact (by decide : 19 ≤ 4 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact h.trans_le (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hu)
  obtain ⟨u,v,hu,hv,_,hv',hc,hw'⟩ := reduce ha hb hw
  have hr := ratio (by omega) hm hs
  have hx : 0 < x := by omega
  have hub : u ≤ 5 * v := by
    apply Nat.le_of_mul_le_mul_right _ hx
    nlinarith [hw'.1,Nat.mul_le_mul_left v (by omega : y + k ≤ 5 * x)]
  exact width hk hm hs hu hv hc hw' (by unfold rate; split <;> omega : rate u v ≤ 6 * D + 1)

/-- 每个固定分母上限只有有限个全表大小候选，起点和长度同时变化。 -/
theorem cutoff (D : ℕ) :
    ∃ Y : ℕ, ∀ k x y a b : ℕ, 2 ≤ k → x + k ≤ y → 0 < a → 0 < b → b ≤ D →
      band x y k a b → budget x y k → y < Y := by
  obtain ⟨K,hK⟩ := OrderLimit.bounded (cap D)
  refine ⟨K * cap D,?_⟩
  intro k x y a b hk hm ha hb hd hw hs
  have hh := height hk hm hs ha hb hd hw
  have hl : k < K := by
    by_contra! hn
    exact hK k hn x y hm (by rw [mul_comm]; exact hh.le) hs
  exact hh.trans_le (Nat.mul_le_mul_right _ hl.le)

/-- 哪怕要求精确命中一对实际项，仍能用有理倍数覆盖任何输入。 -/
theorem cover (hk : 0 < k) (_hm : x + k ≤ y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ band x y k a b := by
  have ha : 0 < y + k := by omega
  have hb : 0 < x + k := by omega
  have hw : band x y k (y + k) (x + k) := by constructor <;> nlinarith
  obtain ⟨a,b,h₁,h₂,_,_,h₃,h₄⟩ := reduce ha hb hw
  exact ⟨a,b,h₁,h₂,h₃,h₄⟩

theorem equivalent :
    (∀ k x y a b : ℕ, 0 < k → x + k ≤ y → 0 < a → 0 < b → a.Coprime b →
      band x y k a b → lcmInterval y k ≠ lcmInterval x k) ↔
    (∀ k x y : ℕ, 0 < k → x + k ≤ y → lcmInterval y k ≠ lcmInterval x k) := by
  constructor
  · intro h k x y hk hm
    obtain ⟨a,b,ha,hb,hc,hw⟩ := cover hk hm
    exact h k x y a b hk hm ha hb hc hw
  exact fun h k x y _ _ hk hm _ _ _ _ => h k x y hk hm

end Erdos677.RationalHeight
