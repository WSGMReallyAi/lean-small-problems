module

public import LeanSmallProblems.Erdos677.PeriodGap
public import LeanSmallProblems.Erdos677.CenterTwice

/-!
# 同一乘积比下的三点间距

两个中心分数的行列式控制三点面积。若三个起点对同余，则原坐标的
二阶行列式含有模数的平方。这里也允许两个坐标使用不同的模数。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period

variable {m n m' n' m'' n'' k A B p q : ℕ}

def wedge (m n m' n' k : ℕ) := center m' k * center n k - center m k * center n' k

def area (m n m' n' m'' n'' : ℕ) :=
  Nat.dist ((m'-m)*(n''-n)) ((m''-m)*(n'-n))

theorem wedge_pos (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (hp : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    m < m' ∧ 0 < wedge m n m' n' k := by
  have h := strict hk hm hm' hn hp
  refine ⟨?_,Nat.sub_pos_of_lt h⟩
  by_contra! hh
  exact h.not_ge (Nat.mul_le_mul (by unfold center; omega) (by unfold center; omega))

theorem area_identity (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (hm'' : n'' + k ≤ m'') (hn : n < n') (hn' : n' < n'')
    (hp : prodI m k * prodI n' k = prodI m' k * prodI n k)
    (hp' : prodI m' k * prodI n'' k = prodI m'' k * prodI n' k) :
    2 * area m n m' n' m'' n'' * center n' k =
      Nat.dist (wedge m n m' n' k * (n''-n')) (wedge m' n' m'' n'' k * (n'-n)) := by
  have h := strict hk hm hm' hn hp
  have h' := strict hk hm' hm'' hn' hp'
  have hh := (wedge_pos hk hm hm' hn hp).1
  have hh' := (wedge_pos hk hm' hm'' hn' hp').1
  unfold area wedge
  rw [← Nat.dist_mul_left, ← Nat.dist_mul_right]
  apply Nat.dist_eq_intro
  zify [hn.le,hn'.le,(hn.trans hn').le,hh.le,(hh.trans hh').le,h.le,h'.le]
  unfold center
  push_cast
  ring_nf

theorem area_lt (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (hm'' : n'' + k ≤ m'') (hn : n < n') (hn' : n' < n'')
    (hd : lcmInterval m k ∣ lcmInterval n k) (hd' : lcmInterval m' k ∣ lcmInterval n' k)
    (hp : prodI m k * prodI n' k = prodI m' k * prodI n k)
    (hp' : prodI m' k * prodI n'' k = prodI m'' k * prodI n' k) :
    2 * area m n m' n' m'' n'' * (n+1) < (n''-n) * (k-1)^2 := by
  have h₁ := separation hk hm hm' hn hd hp (dvd_refl _)
  have h₂ := separation hk hm' hm'' hn' hd' hp' (dvd_refl _)
  have h₃ : (n'-n) * center n'' k ≤ (n''-n) * center n' k := by
    unfold center
    zify [hn.le,(hn.trans hn').le]
    nlinarith only [Int.ofNat_lt.mpr hn', mul_nonneg
      (sub_nonneg.mpr (Int.ofNat_le.mpr hn'.le)) (show 0 ≤ 2 * (n : ℤ) + k + 1 by positivity)]
  apply Nat.lt_of_mul_lt_mul_right (a := center n' k)
  rw [mul_right_comm, area_identity hk hm hm' hm'' hn hn' hp hp']
  have hx : wedge m n m' n' k * (n''-n') * (n+1) < (n''-n)*(k-1)^2*center n' k := by
    rw [mul_right_comm]
    exact (Nat.mul_lt_mul_of_pos_right h₁ (Nat.sub_pos_of_lt hn')).trans_le
      (by rw [mul_comm _ (n''-n'),mul_comm (center n' k),← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hy : wedge m' n' m'' n'' k * (n'-n) * (n+1) < (n''-n)*(k-1)^2*center n' k := by
    calc
      _ ≤ wedge m' n' m'' n'' k * (n'+1) * (n'-n) := by
        rw [mul_right_comm]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ < (center n'' k * (k-1)^2) * (n'-n) :=
        Nat.mul_lt_mul_of_pos_right h₂ (Nat.sub_pos_of_lt hn)
      _ ≤ _ := by linarith only [Nat.mul_le_mul_right ((k-1)^2) h₃]
  rw [← Nat.dist_mul_right]
  unfold Nat.dist
  omega

theorem area_pos (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (hm'' : n'' + k ≤ m'') (hn : n < n') (hn' : n' < n'') (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (he' : prodI m' k * A = prodI n' k * B)
    (he'' : prodI m'' k * A = prodI n'' k * B) : 0 < area m n m' n' m'' n'' := by
  have aux : ∀ {a b}, prodI a k * A = prodI b k * B →
      prodI m k * prodI b k = prodI a k * prodI n k := by
    intro a b hh
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [mul_right_comm _ _ A,mul_right_comm (prodI a k) _ A,he,hh]
    ring
  have hh := (wedge_pos hk hm hm' hn (aux he')).1
  have hh' := (wedge_pos hk hm hm'' (hn.trans hn') (aux he'')).1
  apply Nat.dist_pos_of_ne
  intro heq
  apply line_twice (u := m'-m) hk (by omega) ha (Nat.sub_pos_of_lt hn) he he' he'' _ _ hn hn'
  · unfold center
    zify [hn.le,hh.le]
    ring
  · unfold center
    zify [hn.le,hh.le,hh'.le,(hn.trans hn').le] at heq ⊢
    linarith only [heq]

theorem grid_gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (hm'' : n'' + k ≤ m'') (hn : n < n') (hn' : n' < n'')
    (hd : lcmInterval m k ∣ lcmInterval n k) (hd' : lcmInterval m' k ∣ lcmInterval n' k)
    (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (he' : prodI m' k * A = prodI n' k * B)
    (he'' : prodI m'' k * A = prodI n'' k * B)
    (hu : m ≡ m' [MOD p]) (hu' : m ≡ m'' [MOD p])
    (hv : n ≡ n' [MOD q]) (hv' : n ≡ n'' [MOD q]) :
    2 * (p * q) * (n+1) < (n''-n) * (k-1)^2 := by
  have aux : ∀ {a b c d}, prodI a k * A = prodI b k * B →
      prodI c k * A = prodI d k * B → prodI a k * prodI d k = prodI c k * prodI b k := by
    intro a b c d h₁ h₂
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [mul_right_comm _ _ A,mul_right_comm (prodI c k) _ A,h₁,h₂]
    ring
  have hh := (wedge_pos hk hm hm' hn (aux he he')).1
  have hh' := (wedge_pos hk hm hm'' (hn.trans hn') (aux he he'')).1
  have hmul : p*q ∣ area m n m' n' m'' n'' := by
    have hx := Nat.mul_dvd_mul ((Nat.modEq_iff_dvd' hh.le).mp hu)
      ((Nat.modEq_iff_dvd' (hn.trans hn').le).mp hv')
    have hy := Nat.mul_dvd_mul ((Nat.modEq_iff_dvd' hh'.le).mp hu')
      ((Nat.modEq_iff_dvd' hn.le).mp hv)
    exact dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx)
  have hl := Nat.le_of_dvd (area_pos hk hm hm' hm'' hn hn' ha he he' he'') hmul
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans_lt
    (area_lt hk hm hm' hm'' hn hn' hd hd' (aux he he') (aux he' he''))

/-- 同一周期类内每隔一组真实碰撞，间隔下界含周期的平方。 -/
theorem triangle_gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (hm'' : n'' + k ≤ m'') (hn : n < n') (hn' : n' < n'')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (he'' : lcmInterval m'' k = lcmInterval n'' k) (hq : Nat.lcmUpto (k - 1) ∣ q)
    (hu : m ≡ m' [MOD q]) (hu' : m ≡ m'' [MOD q])
    (hv : n ≡ n' [MOD q]) (hv' : n ≡ n'' [MOD q]) :
    2 * q ^ 2 * (n+1) < (n''-n) * (k-1)^2 := by
  have hp := (exact_ratio _ _ _).mp he
  have hp' := (exact_ratio _ _ _).mp he'
  have hp'' := (exact_ratio _ _ _).mp he''
  rw [sq]
  refine grid_gap hk hm hm' hm'' hn hn' he.dvd he'.dvd (coef_pos _ _ _) hp ?_ ?_ hu hu' hv hv'
  · simpa only [coef,periodic (hu.of_dvd hq),periodic (hv.of_dvd hq)] using! hp'
  · simpa only [coef,periodic (hu'.of_dvd hq),periodic (hv'.of_dvd hq)] using! hp''

end Erdos677.RatioGap
