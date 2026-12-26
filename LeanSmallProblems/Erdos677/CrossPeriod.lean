module

public import LeanSmallProblems.Erdos677.BandTest
public import LeanSmallProblems.Erdos677.BandUnique

/-!
# 不同周期类和高度带的共用范围

两个周期类的模数可以不同。先检查公共剩余类，再计算两个高度带的交集
能否容纳相应的中心。即使两个候选分别位于各自的带中而不都在交集内，
当中心比和公共模数满足定量关系时，幂界也足以锁定共同的中心斜率。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period

variable {a b a' b' q q' g k N N' m n m' n' : ℕ}

theorem powers_actual (hp : Nat.lcmUpto (k - 1) ∣ q) (hf : frame a b k q N m n)
    (h : powers a b k m n) : powers m n k m n := by
  simpa only [powers,coef,periodic (hf.2.1.of_dvd hp),periodic (hf.2.2.1.of_dvd hp)] using! h

theorem common_coef (hp : Nat.lcmUpto (k - 1) ∣ g)
    (hx : m ≡ m' [MOD g]) (hy : n ≡ n' [MOD g]) :
    coef n m k = coef n' m' k ∧ coef m n k = coef m' n' k := by
  simp only [coef,periodic (hx.of_dvd hp),periodic (hy.of_dvd hp),and_self]

theorem compare_classes (hx : m ≡ a [MOD q]) (hx' : m' ≡ a' [MOD q'])
    (ha : a ≡ a' [MOD q.gcd q']) : m ≡ m' [MOD q.gcd q'] :=
  ((hx.of_dvd (Nat.gcd_dvd_left q q')).trans ha).trans
    (hx'.symm.of_dvd (Nat.gcd_dvd_right q q'))

theorem cross_slope (hk : 2 ≤ k) (hg : 4 * (k - 1) ^ 2 ≤ g)
    (hp : Nat.lcmUpto (k - 1) ∣ g) (hx : m ≡ m' [MOD g]) (hy : n ≡ n' [MOD g])
    (h : powers m n k m n) (h' : powers m' n' k m' n')
    (hl : 2 * (k - 1) ≤ center n k) (hl' : 2 * (k - 1) ≤ center n' k)
    (hu : center n' k ≤ 2 * center n k) (hu' : center n k ≤ 2 * center n' k) :
    center m' k * center n k = center m k * center n' k := by
  obtain ⟨ha,hb⟩ := common_coef hp hx hy
  have hs : powers m n k m' n' := by simpa only [powers,ha,hb] using! h'
  have h₁ := ((hx.mul_left' 2).add_right k).add_right 1
  have h₂ := ((hy.mul_left' 2).add_right k).add_right 1
  have hc := pow_pos (coef_pos n m k) 2
  exact Nat.le_antisymm (ordered hk hg hl hu hc h.1 h.2 hs.2 h₁ h₂)
    (ordered hk hg hl' hu' hc h.1 hs.2 h.2 h₁.symm h₂.symm)

/-- 逐向检验公共模数和中心比的关系，无须先固定高度带比。 -/
theorem ordered_mod {X Y X' Y' A B : ℕ} (hk : 0 < k) (hy : k - 1 < Y)
    (hg : 2 * (k - 1) ^ 2 * Y' ≤ g * Y)
    (ha : 0 < A) (hb : B ≤ 16 ^ k * A) (h : SquareBounds X Y A B k)
    (h' : SquareBounds X' Y' A B k)
    (hdq : X * Y' ≡ X' * Y [MOD 2 * g]) :
    X' * Y ≤ X * Y' := by
  by_contra! ht
  have hc := cross_le hk ha h h'
  have hp : 0 < X' := Nat.pos_of_mul_pos_right ht.bot_lt
  have hu : 0 < X * Y' := by
    have hw := Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)
    have hh := (Nat.mul_pos (Nat.pow_pos hp : 0 < X' ^ 2) (Nat.sub_pos_of_lt hw)).trans_le hc
    rw [← mul_pow] at hh
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at hh)
  have hd : 2 * g ∣ X' * Y - X * Y' := (Nat.modEq_iff_dvd' ht.le).mp hdq
  have hj : X * Y' + 2 * g ≤ X' * Y := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
    omega
  have hl : (X' * Y) ^ 2 ≤ (X * Y') ^ 2 + X' ^ 2 * (k - 1) ^ 2 := by
    rw [Nat.mul_sub] at hc
    rw [mul_pow,mul_pow]
    omega
  have hhi : X' ^ 2 * (k - 1) ^ 2 ≤ X' * Y * (2 * g) := by
    have h₁ := Nat.mul_le_mul_right (X' * (k - 1) ^ 2) (upper_four hk ha hb h')
    linarith only [h₁,Nat.mul_le_mul_left X' hg]
  nlinarith only [Nat.mul_lt_mul_of_pos_right ht hu,Nat.mul_le_mul_left (X' * Y) hj,hl,hhi]

/-- 逐向检验公共模数和中心比的关系，无须先固定高度带比。 -/
theorem ordered_gap {X Y X' Y' A B : ℕ} (hk : 0 < k) (hy : k - 1 < Y)
    (hg : 2 * (k - 1) ^ 2 * Y' ≤ g * Y)
    (ha : 0 < A) (hb : B ≤ 16 ^ k * A) (h : SquareBounds X Y A B k)
    (h' : SquareBounds X' Y' A B k) (hxq : X ≡ X' [MOD 2 * g]) (hyq : Y ≡ Y' [MOD 2 * g]) :
    X' * Y ≤ X * Y' :=
  ordered_mod hk hy hg ha hb h h' (hxq.mul hyq.symm)

theorem cross_slope_bound (hk : 0 < k)
    (hp : Nat.lcmUpto (k - 1) ∣ g) (hx : m ≡ m' [MOD g]) (hy : n ≡ n' [MOD g])
    (h : powers m n k m n) (h' : powers m' n' k m' n')
    (hu : 2 * (k - 1) ^ 2 * center n' k ≤ g * center n k)
    (hu' : 2 * (k - 1) ^ 2 * center n k ≤ g * center n' k) :
    center m' k * center n k = center m k * center n' k := by
  obtain ⟨ha,hb⟩ := common_coef hp hx hy
  have hs : powers m n k m' n' := by simpa only [powers,ha,hb] using! h'
  have h₁ := ((hx.mul_left' 2).add_right k).add_right 1
  have h₂ := ((hy.mul_left' 2).add_right k).add_right 1
  have hc := pow_pos (coef_pos n m k) 2
  have hl : k - 1 < center n k := by unfold center; omega
  have hl' : k - 1 < center n' k := by unfold center; omega
  exact Nat.le_antisymm (ordered_gap hk hl hu hc h.1 h.2 hs.2 h₁ h₂)
    (ordered_gap hk hl' hu' hc h.1 hs.2 h.2 h₁.symm h₂.symm)

theorem cross_slope_four (hk : 2 ≤ k) (hg : 8 * (k - 1) ^ 2 ≤ g)
    (hp : Nat.lcmUpto (k - 1) ∣ g) (hx : m ≡ m' [MOD g]) (hy : n ≡ n' [MOD g])
    (h : powers m n k m n) (h' : powers m' n' k m' n')
    (_hl : 2 * (k - 1) ≤ center n k) (_hl' : 2 * (k - 1) ≤ center n' k)
    (hu : center n' k ≤ 4 * center n k) (hu' : center n k ≤ 4 * center n' k) :
    center m' k * center n k = center m k * center n' k := by
  apply cross_slope_bound (by omega) hp hx hy h h'
  · linarith only [Nat.mul_le_mul_right (center n k) hg,
      Nat.mul_le_mul_left ((k - 1)^2) hu]
  · linarith only [Nat.mul_le_mul_right (center n' k) hg,
      Nat.mul_le_mul_left ((k - 1)^2) hu']

/-- 仅要求两带相交，两个待比较点分别位于各自的带内即可。 -/
theorem overlap_slope (hk : 0 < k) (hg : 8 * (k - 1) ^ 2 ≤ q.gcd q')
    (hp : Nat.lcmUpto (k - 1) ∣ q) (hp' : Nat.lcmUpto (k - 1) ∣ q')
    (ha : a ≡ a' [MOD q.gcd q']) (hb : b ≡ b' [MOD q.gcd q'])
    (hf : frame a b k q N m n) (hf' : frame a' b' k q' N' m' n')
    (h : powers a b k m n) (h' : powers a' b' k m' n')
    (hN : N ≤ 2 * N') (hN' : N' ≤ 2 * N) :
    center m' k * center n k = center m k * center n' k := by
  have hu : center n' k ≤ 4 * center n k := by
    linarith only [hf'.2.2.2.2,hf.2.2.2.1,Nat.mul_le_mul_left k hN']
  have hu' : center n k ≤ 4 * center n' k := by
    linarith only [hf.2.2.2.2,hf'.2.2.2.1,Nat.mul_le_mul_left k hN]
  apply cross_slope_bound hk (Nat.dvd_gcd hp hp') (compare_classes hf.2.1 hf'.2.1 ha)
    (compare_classes hf.2.2.1 hf'.2.2.1 hb) (powers_actual hp hf h) (powers_actual hp' hf' h')
  · linarith only [Nat.mul_le_mul_right (center n k) hg,
      Nat.mul_le_mul_left ((k - 1)^2) hu]
  · linarith only [Nat.mul_le_mul_right (center n' k) hg,
      Nat.mul_le_mul_left ((k - 1)^2) hu']

/-- 从下限 L 开始，第一个模 q 余 b 的自然数。 -/
def firstAt (L b q : ℕ) := L + (b + q - L % q) % q

theorem firstAt_spec (L b : ℕ) (hq : 0 < q) :
    L ≤ firstAt L b q ∧ firstAt L b q ≡ b [MOD q] ∧
      ∀ x : ℕ, L ≤ x → x ≡ b [MOD q] → firstAt L b q ≤ x := by
  have h₁ := Nat.mod_lt L hq
  have h₂ := Nat.mod_lt (b + q - L % q) hq
  have h : firstAt L b q ≡ b [MOD q] := by
    apply ((Nat.mod_modEq L q).symm.add (Nat.mod_modEq (b + q - L % q) q)).trans
    rw [Nat.add_sub_of_le (show L % q ≤ b + q by omega)]
    exact Nat.add_modEq_right
  refine ⟨Nat.le_add_right _ _,h,?_⟩
  intro x hl hx
  apply (h.trans hx.symm).le_of_lt_add
  unfold firstAt
  omega

def firstLeft (k N N' : ℕ) (hb : b ≡ b' [MOD q.gcd q']) : ℕ :=
  firstAt ((max (k * N) (k * N') - k) / 2) (Nat.chineseRemainder' hb) (q.lcm q')

theorem firstLeft_spec (hq : 0 < q) (hq' : 0 < q') (k N N' : ℕ)
    (hb : b ≡ b' [MOD q.gcd q']) :
    let z := firstLeft k N N' hb
    z ≡ b [MOD q] ∧ z ≡ b' [MOD q'] ∧
    k * N ≤ center z k ∧ k * N' ≤ center z k ∧
    ∀ x : ℕ, x ≡ b [MOD q] → x ≡ b' [MOD q'] →
      k * N ≤ center x k → k * N' ≤ center x k → z ≤ x := by
  obtain ⟨hl,hz,hmin⟩ := firstAt_spec ((max (k * N) (k * N') - k) / 2)
    (Nat.chineseRemainder' hb) (Nat.lcm_pos hq hq')
  obtain ⟨hu,hv⟩ := (Nat.chineseRemainder' hb).property
  unfold firstLeft center
  refine ⟨(hz.of_dvd (Nat.dvd_lcm_left _ _)).trans hu,
    (hz.of_dvd (Nat.dvd_lcm_right _ _)).trans hv,by omega,by omega,?_⟩
  intro x hx hx' h₁ h₂
  exact hmin x (by omega) (Nat.mod_lcm (hx.trans hu.symm) (hx'.trans hv.symm))

/-- 同余相容和两个高度带相交仍可能没有适当的整数起点。
检查共同左起点的首个代表元便给出充要条件。 -/
theorem frames_iff (hq : 0 < q) (hq' : 0 < q') :
    (∃ m n, frame a b k q N m n ∧ frame a' b' k q' N' m n) ↔
    a ≡ a' [MOD q.gcd q'] ∧ ∃ hb : b ≡ b' [MOD q.gcd q'],
      center (firstLeft k N N' hb) k ≤ min (2 * k * N) (2 * k * N') := by
  constructor
  · rintro ⟨m,n,⟨_,hx,hy,h₁,h₂⟩,⟨_,hx',hy',h₃,h₄⟩⟩
    have ha := (hx.symm.of_dvd (Nat.gcd_dvd_left q q')).trans
      (hx'.of_dvd (Nat.gcd_dvd_right q q'))
    have hb := (hy.symm.of_dvd (Nat.gcd_dvd_left q q')).trans
      (hy'.of_dvd (Nat.gcd_dvd_right q q'))
    refine ⟨ha,hb,?_⟩
    have h := (firstLeft_spec hq hq' k N N' hb).2.2.2.2 n hy hy' h₁ h₃
    unfold center at *
    omega
  · rintro ⟨ha,hb,h⟩
    obtain ⟨hy,hy',h₁,h₂,_⟩ := firstLeft_spec hq hq' k N N' hb
    obtain ⟨hm,hx,_⟩ := firstAt_spec (firstLeft k N N' hb + k) (Nat.chineseRemainder' ha)
      (Nat.lcm_pos hq hq')
    obtain ⟨hu,hv⟩ := (Nat.chineseRemainder' ha).property
    exact ⟨_,_,⟨hm,(hx.of_dvd (Nat.dvd_lcm_left _ _)).trans hu,hy,h₁,(le_min_iff.mp h).1⟩,
      hm,(hx.of_dvd (Nat.dvd_lcm_right _ _)).trans hv,hy',h₂,(le_min_iff.mp h).2⟩

/-- 长度足够大时，合法模数的最大公因数自动达到相交带所需的门槛。 -/
theorem common_modulus (hk : 11 ≤ k) (hp : Nat.lcmUpto (k - 1) ∣ q)
    (hp' : Nat.lcmUpto (k - 1) ∣ q') (hq : 0 < q) : 8 * (k - 1) ^ 2 ≤ q.gcd q' := by
  have h : ∀ t : ℕ, 10 ≤ t → 8 * t ^ 2 ≤ 2 ^ t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      rw [pow_succ _ t]
      nlinarith
  exact ((h (k - 1) (by omega)).trans (Chebyshev.two_pow_le_lcmUpto (by omega))).trans
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq) (Nat.dvd_gcd hp hp'))

end Erdos677.RatioGap
