module

public import LeanSmallProblems.Erdos677.BandMatch

/-!
# Erdős 677 的素数幂拆分

在差线和和线上同时使用乘积比。保留一次同余的完整模数，限制一个
素数幂在窗口最小公倍数与整数商之间的拆分。
-/

@[expose] public section
namespace Erdos677.Lift
open Finset Packets Overlap Diagonal

/-- 格子从零开始编号，实际成员是 m + i + 1 和 n + j + 1。 -/
def weight (k A B i j : ℕ) := A * (k - 1).choose j + B * (k - 1).choose i

/-- 选差线时下标和为奇，选和线时下标和为偶。 -/
def aligned (x y i j D : ℕ) : Prop :=
  (x = y + D ∧ Odd (i + j)) ∨ (x + y = D ∧ Even (i + j))

theorem local_dvd {m n k A B q h i j D : ℕ}
    (he : prodI m k * A = prodI n k * B) (hi : i < k) (hj : j < k)
    (ha : aligned (m + i + 1) (n + j + 1) i j D) (hy : q ∣ n + j + 1)
    (hv : h ∣ q / q.gcd (Nat.lcmUpto k)) (hd : q * h ∣ D) :
    q * h ∣ weight k A B i j * (n + j + 1) := by
  have hq := (dvd_mul_right q h).trans hd
  have hx : q ∣ m + i + 1 := by
    rcases ha with ⟨hx,_⟩ | ⟨hx,_⟩
    · rw [hx]; exact dvd_add hy hq
    · rw [← hx] at hq
      exact (Nat.dvd_add_iff_left hy).mpr hq
  let N : ℤ := (q : ℤ) * h
  have hn : N ∣ (q : ℤ) * (↑(q / q.gcd (Nat.lcmUpto k)) : ℤ) :=
    mul_dvd_mul dvd_rfl (by exact_mod_cast hv)
  have h₁ := (linear_full hi hx).of_dvd hn
  have h₂ := (linear_full hj hy).of_dvd hn
  have hc :
      (A : ℤ) * coeff k j * ((m : ℤ) + i + 1) ≡ B * coeff k i * ((n : ℤ) + j + 1) [ZMOD N] := by
    apply (h₁.mul_left ((A : ℤ) * coeff k j)).symm.trans
    apply Int.ModEq.trans _ (h₂.mul_left ((B : ℤ) * coeff k i))
    apply congrArg (fun t : ℤ ↦ t % N)
    linear_combination coeff k i * coeff k j * ratio he
  have hs : N ∣ ((m : ℤ) + i + 1) + (-1 : ℤ) ^ (i + j) * ((n : ℤ) + j + 1) := by
    have hD : N ∣ (D : ℤ) := by unfold N; exact_mod_cast hd
    convert hD using 1
    rcases ha with ⟨hx,ho⟩ | ⟨hx,he'⟩
    · rw [ho.neg_one_pow]; omega
    · rw [he'.neg_one_pow]; omega
  have hw := dvd_sub (dvd_mul_of_dvd_right hs ((A : ℤ) * coeff k j))
    (Int.modEq_iff_dvd.mp hc.symm)
  have ht : N ∣ (weight k A B i j : ℤ) * ((n : ℤ) + j + 1) := by
    have hu : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by rw [← sq,← pow_mul,mul_comm,pow_mul]; simp
    have hv' : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by rw [← sq,← pow_mul,mul_comm,pow_mul]; simp
    rw [pow_add] at hw
    unfold coeff at hw
    have hs' : (-1 : ℤ) ^ j * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ j) = (-1 : ℤ) ^ i := by
      rw [mul_left_comm,hv',mul_one]
    convert dvd_mul_of_dvd_left hw ((-1 : ℤ) ^ i) using 1
    unfold weight
    push_cast
    linear_combination
      -(A : ℤ) * (↑((k - 1).choose j) : ℤ) * ((n : ℤ) + j + 1) * (-1 : ℤ) ^ i * hs' -
      ((A : ℤ) * (↑((k - 1).choose j) : ℤ) + B * (↑((k - 1).choose i) : ℤ)) *
        ((n : ℤ) + j + 1) * hu
  unfold N at ht
  exact_mod_cast ht

/-- 在一格内保留两边的全部重数，约去成员后直接限制权重。 -/
theorem cell_dvd_weight {m n k A B i j D : ℕ}
    (he : prodI m k * A = prodI n k * B) (hi : i < k) (hj : j < k)
    (ha : aligned (m + i + 1) (n + j + 1) i j D) :
    let q := D.gcd (n + j + 1)
    (q / q.gcd (Nat.lcmUpto k)).gcd (D / q) ∣ weight k A B i j := by
  let y := n + j + 1
  let q := D.gcd y
  let h := (q / q.gcd (Nat.lcmUpto k)).gcd (D / q)
  have hq : 0 < q := Nat.gcd_pos_of_pos_right D (by unfold y; omega)
  have hy : q ∣ y := Nat.gcd_dvd_right _ _
  have hd : h ∣ D / q := Nat.gcd_dvd_right _ _
  have hc : h.Coprime (y / q) :=
    Nat.Coprime.of_dvd_left hd (Nat.coprime_div_gcd_div_gcd hq)
  have ht : q * h ∣ weight k A B i j * y := local_dvd he hi hj ha hy
    (Nat.gcd_dvd_left _ _) ((Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp hd)
  apply hc.dvd_of_dvd_mul_right
  apply (Nat.mul_dvd_mul_iff_left hq).mp
  rw [mul_left_comm,Nat.mul_div_cancel' hy]
  exact ht

/-- 整个左窗口都能与右区间的一格配对。 -/
def window (m n k D b l : ℕ) : Prop :=
  ∀ y ∈ Ioc b (b + l), ∃ i < k, ∃ j < k, y = n + j + 1 ∧ aligned (m + i + 1) y i j D

theorem split_weight {m n k D b l A B p e : ℕ}
    (he : prodI m k * A = prodI n k * B) (hw : window m n k D b l)
    (hp : p.Prime) (he' : 0 < e)
    (hg : p ^ e ∣ common D b l) (hr : p ^ e ∣ residual D b l) :
    ∃ i < k, ∃ j < k, n + j + 1 ∈ Ioc b (b + l) ∧ aligned (m + i + 1) (n + j + 1) i j D ∧
      p ^ e ∣ Nat.lcmUpto k * weight k A B i j := by
  obtain ⟨y,hy,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he'
    (hg.trans (Nat.gcd_dvd_right D (lcmInterval b l)))
  obtain ⟨i,hi,j,hj,rfl,ha⟩ := hw y hy
  refine ⟨i,hi,j,hj,hy,ha,?_⟩
  let q := D.gcd (n + j + 1)
  have hq : p ^ e ∣ q := Nat.dvd_gcd (hg.trans (Nat.gcd_dvd_left _ _)) hd
  have hc : q ∣ common D b l := Nat.gcd_dvd_gcd_of_dvd_right D
    (dvd_lcmInterval (mem_Ioc.mp hy).1 (mem_Ioc.mp hy).2)
  have h : p ^ e ∣ D / q := by
    apply (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mpr
    exact (Nat.mul_dvd_mul hc hr).trans (by rw [factor])
  have hl := Nat.lcmUpto_pos k
  apply (outside_iff hl).mp
  apply dvd_trans _ (cell_dvd_weight he hi hj ha)
  exact Nat.dvd_gcd ((outside_iff hl).mpr (hq.trans ((outside_iff hl).mp dvd_rfl)))
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans h)

/-- 所有共享的素数幂同时受同一组权重控制。 -/
theorem window_dvd {m n k D b l A B W : ℕ}
    (he : prodI m k * A = prodI n k * B) (hw : window m n k D b l)
    (hW : ∀ i < k, ∀ j < k, n + j + 1 ∈ Ioc b (b + l) → aligned (m + i + 1) (n + j + 1) i j D →
      weight k A B i j ∣ W) :
    (common D b l).gcd (residual D b l) ∣ Nat.lcmUpto k * W := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases h : e = 0
  · simp [h]
  obtain ⟨hg,hr⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨i,hi,j,hj,hy,ha,ht⟩ := split_weight he hw hp (Nat.pos_of_ne_zero h) hg hr
  exact ht.trans (Nat.mul_dvd_mul_left _ (hW i hi j hj hy ha))

def ceiling (k : ℕ) := 2 * (Nat.lcmUpto k) ^ 2

theorem shared_bound {m n k D b l p e : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k ∣ lcmInterval n k) (hw : window m n k D b l)
    (hp : p.Prime) (he' : 0 < e)
    (hg : p ^ e ∣ common D b l) (hr : p ^ e ∣ residual D b l) :
    p ≤ ceiling k ∧ p ^ e ≤ Nat.lcmUpto k * ceiling k := by
  obtain ⟨A,B,hA,hAB,hB,hh⟩ := small_ratio hk hm le_rfl he
  obtain ⟨i,hi,j,hj,_,_,ht⟩ := split_weight hh hw hp he' hg hr
  have hl := Nat.lcmUpto_pos k
  have h₁ := Nat.le_of_dvd hl hB
  have h₂ : 0 < weight k A B i j := Nat.add_pos_left
    (Nat.mul_pos hA (Nat.choose_pos (by omega))) _
  have h₃ : weight k A B i j ≤ ceiling k := by
    unfold weight ceiling
    rw [two_mul,sq]
    exact Nat.add_le_add
      (Nat.mul_le_mul (hAB.le.trans h₁) (Nat.le_of_dvd hl (Cross.coeff_dvd (by omega))))
      (Nat.mul_le_mul h₁ (Nat.le_of_dvd hl (Cross.coeff_dvd (by omega))))
  refine ⟨?_,(Nat.le_of_dvd (Nat.mul_pos hl h₂) ht).trans (Nat.mul_le_mul_left _ h₃)⟩
  rcases hp.dvd_mul.mp ((dvd_pow_self p he'.ne').trans ht) with h | h
  · apply (Nat.le_of_dvd hl h).trans
    unfold ceiling
    rw [two_mul,sq]
    exact (Nat.le_mul_of_pos_left _ hl).trans (Nat.le_add_right _ _)
  · exact (Nat.le_of_dvd h₂ h).trans h₃

/-- H 是任一被区间吸收的素数幂的平方上界。 -/
def large (k H p e : ℕ) : Prop :=
  H < (p ^ e) ^ 2 ∧ (e = 1 ∨ ceiling k < p ∨ (Nat.lcmUpto k * ceiling k) ^ 2 * H < (p ^ e) ^ 2)

private lemma comparable {p e a b : ℕ} (hp : p.Prime) (ha : a ∣ p ^ e) (hb : b ∣ p ^ e)
    (hle : a ≤ b) : a ∣ b := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  exact Nat.pow_dvd_pow _ ((pow_le_pow_iff_right₀ hp.one_lt).mp hle)

/-- 若原素数幂超界，则要么共同因子一侧超界，要么整数商一侧超界。 -/
theorem transfer {m n k D b l p e H : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k ∣ lcmInterval n k) (hw : window m n k D b l)
    (hp : p.Prime) (hD : 0 < D) (hd : p ^ e ∣ D) (hl : large k H p e)
    (hG : ∀ f : ℕ, p ^ f ∣ common D b l → (p ^ f) ^ 2 ≤ H) :
    H < (residual D b l) ^ 2 := by
  by_contra! hs
  let a := (p ^ e).gcd (common D b l)
  let r := p ^ e / a
  have ha : a ∣ p ^ e := Nat.gcd_dvd_left _ _
  have hg : a ∣ common D b l := Nat.gcd_dvd_right _ _
  have hr : r ∣ p ^ e := Nat.div_dvd_of_dvd ha
  have hf : a * r = p ^ e := Nat.mul_div_cancel' ha
  have hR : r ∣ residual D b l := by
    apply (outside_iff (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left D (lcmInterval b l)) hD)).mpr
    exact hd.trans (dvd_of_eq (factor D b l).symm)
  have h₁ : a ^ 2 ≤ H := by
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp ha
    rw [hi] at hg ⊢
    exact hG i hg
  have h₂ : r ^ 2 ≤ H := (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) hD) hR) _).trans hs
  have h₃ : 1 < min a r := by
    rw [lt_min_iff]
    constructor
    · by_contra! h
      have hu : p ^ e ≤ r := hf ▸ (by simpa using Nat.mul_le_mul_right r h : a * r ≤ r)
      exact hl.1.not_ge ((Nat.pow_le_pow_left hu _).trans h₂)
    · by_contra! h
      have hu : p ^ e ≤ a := hf ▸ (by simpa using Nat.mul_le_mul_left a h : a * r ≤ a)
      exact hl.1.not_ge ((Nat.pow_le_pow_left hu _).trans h₁)
  have h₄ : min a r ∣ a ∧ min a r ∣ r := by
    rcases le_total a r with h | h
    · rw [min_eq_left h]; exact ⟨dvd_rfl,comparable hp ha hr h⟩
    · rw [min_eq_right h]; exact ⟨comparable hp hr ha h,dvd_rfl⟩
  obtain ⟨f,_,hmin⟩ := (Nat.dvd_prime_pow hp).mp (h₄.1.trans ha)
  have hf' : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; simp [hmin] at h₃)
  obtain ⟨h₅,h₆⟩ := shared_bound hk hm he hw hp hf'
    (hmin ▸ h₄.1.trans hg) (hmin ▸ h₄.2.trans hR)
  rcases hl.2 with h | h | h
  · rw [h,pow_one] at ha
    rcases (Nat.dvd_prime hp).mp ha with hu | hu
    · exact (lt_min_iff.mp h₃).1.ne hu.symm
    · rw [hu] at h₁
      exact hl.1.not_ge (by simpa only [h,pow_one] using h₁)
  · exact h.not_ge h₅
  · rw [← hmin] at h₆
    apply h.not_ge
    rw [← hf,← min_mul_max,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h₆ _) (by
      rcases le_total a r with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h])

def H (m n k : ℕ) := (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k)

theorem residual_large {m n k D b l p e : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hw : window m n k D b l)
    (hp : p.Prime) (hD : 0 < D) (hd : p ^ e ∣ D) (hl : large k (H m n k) p e) :
    H m n k < (residual D b l) ^ 2 := by
  apply transfer (by omega) hm he.dvd hw hp hD hd hl
  have h₁ : 1 ≤ H m n k := by
    have := Nat.lcmUpto_pos k
    unfold H
    exact Nat.succ_le_of_lt (by positivity)
  intro f hf
  by_cases h : f = 0
  · simpa [h] using h₁
  apply Cross.power_square hk hm he hp (Nat.pos_of_ne_zero h)
  rw [he]
  apply (hf.trans (Nat.gcd_dvd_right _ _)).trans
  apply Finset.lcm_dvd
  intro y hy
  obtain ⟨i,hi,j,hj,rfl,_⟩ := hw y hy
  change n + j + 1 ∣ lcmInterval n k
  exact dvd_lcmInterval (by omega) (by omega)

end Erdos677.Lift
