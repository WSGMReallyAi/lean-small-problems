module

public import LeanSmallProblems.Erdos677.RayNumerator
public import LeanSmallProblems.Erdos677.RayRecovery
public import LeanSmallProblems.Erdos677.ThinTest

/-!
# 固定分母后的全高度反解

固定 k、周期类和一个中心分母 q。若 q 乘标准代表元的中心较小，直接读同余。
否则由分母和两组整数幂比较确定分子。随后使用平方区间恢复尺度。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k m n p q a b g Q : ℕ}

/-- Q 为起点周期，q 为中心比例 p/q 的分母。两个模数无需互素。 -/
def readP (Q q k a b : ℕ) : ℕ :=
  if 4 * q * center (b % Q) k < 2 * Q then
    (q * center a k % (2 * Q)) / center (b % Q) k
  else numerator q k (coef b a k) (coef a b k)

def point (Q q k a b : ℕ) := decode (readP Q q k a b) q k a b

private lemma large {y Y : ℕ} (hQ : 18 * (k - 1) ^ 4 ≤ Q)
    (hy : Y ≤ y) (ht : 2 * Q ≤ 4 * q * Y) (he : y = q * g) (hg : 0 < g) :
    3 * (k - 1) ^ 2 ≤ q * g ^ 2 := by
  have hq : q ≤ y := he.symm ▸ Nat.le_mul_of_pos_right _ hg
  have hu : (3 * (k - 1) ^ 2) ^ 2 ≤ y ^ 2 := by
    linarith only [hQ,ht,Nat.mul_le_mul hq hy]
  have hv := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hu
  rw [he] at hv
  exact hv.trans (Nat.mul_le_mul_left _ (by nlinarith))

theorem readP_eq (hk : 3 ≤ k) (hQ : 18 * (k - 1) ^ 4 ≤ Q)
    (hL : Nat.lcmUpto (k - 1) ∣ Q) (hm : n + k ≤ m)
    (hma : m ≡ a [MOD Q]) (hnb : n ≡ b [MOD Q])
    (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) :
    readP Q q k a b = p := by
  have h₀ : 0 < k := by omega
  have hy' : 0 < q * g := by rw [← hy]; unfold center; omega
  have hg := Nat.pos_of_mul_pos_left hy'
  have hq := Nat.pos_of_mul_pos_right hy'
  have h₄ := center_le_four h₀ hm (dvd_of_eq he)
  rw [hx,hy,← mul_assoc] at h₄
  have hp := Nat.le_of_mul_le_mul_right h₄ hg
  unfold readP
  split
  · rename_i hsmall
    have hn : n ≡ b % Q [MOD Q] := hnb.trans (Nat.mod_modEq _ _).symm
    have hc : center m k ≡ center a k [MOD 2 * Q] :=
      ((hma.mul_left' 2).add_right k).add_right 1
    have hd : center n k ≡ center (b % Q) k [MOD 2 * Q] :=
      ((hn.mul_left' 2).add_right k).add_right 1
    have hs : q * center a k ≡ p * center (b % Q) k [MOD 2 * Q] := by
      apply (hc.symm.mul_left q).trans
      rw [show q * center m k = p * center n k by rw [hx,hy]; ring]
      exact hd.mul_left p
    have hh := (Nat.mul_le_mul_right (center (b % Q) k) hp).trans_lt hsmall
    rw [show q * center a k % (2 * Q) = p * center (b % Q) k from
      (show q * center a k % (2 * Q) = p * center (b % Q) k % (2 * Q) from hs).trans
        (Nat.mod_eq_of_lt hh)]
    exact Nat.mul_div_cancel _ (by unfold center; omega)
  · rename_i hhigh
    have hmin : b % Q ≤ n := by
      rw [← show n % Q = b % Q from hnb]
      exact Nat.mod_le _ _
    have ht := large hQ (show center (b % Q) k ≤ center n k by unfold center; omega)
      (le_of_not_gt hhigh) hy hg
    obtain ⟨hA,hB⟩ := common_coef hL hma hnb
    rw [← hA,← hB]
    have hp' : q ≤ p := Nat.le_of_mul_le_mul_right
      (by rw [← hx,← hy]; unfold center; omega) hg
    have hd := leading hp' (true_cross hk (by omega : n < m) (coef_pos _ _ _)
      ((exact_ratio _ _ _).mp he) hx hy)
    have hu := (collision_bounds h₀ hm he).2.2
    rw [hx,hy] at hu
    exact numerator_eq hq hg hp ht hd hu

theorem point_eq (hk : 3 ≤ k) (hQ : 18 * (k - 1) ^ 4 ≤ Q)
    (hL : Nat.lcmUpto (k - 1) ∣ Q) (hm : n + k ≤ m)
    (hma : m ≡ a [MOD Q]) (hnb : n ≡ b [MOD Q])
    (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) :
    point Q q k a b = (m, n) := by
  rw [point,readP_eq hk hQ hL hm hma hnb hx hy he]
  exact (recover hk ⟨hm,hma.of_dvd hL,hnb.of_dvd hL,g,hx,hy⟩ he).2

def denominator (m n k : ℕ) :=
  center n k / (center m k).gcd (center n k)

theorem denominator_pos (m n k : ℕ) : 0 < denominator m n k := by
  have hy : 0 < center n k := by unfold center; omega
  exact Nat.div_pos (Nat.gcd_le_right _ hy) (Nat.gcd_pos_of_pos_right _ hy)

def label (Q q k a b m n : ℕ) : Prop :=
  n + k ≤ m ∧ m ≡ a [MOD Q] ∧ n ≡ b [MOD Q] ∧ denominator m n k = q

theorem labeled_point (hk : 3 ≤ k) (hQ : 18 * (k - 1) ^ 4 ≤ Q)
    (hL : Nat.lcmUpto (k - 1) ∣ Q) (hf : label Q q k a b m n)
    (he : lcmInterval m k = lcmInterval n k) :
    point Q q k a b = (m, n) := by
  obtain ⟨hm,hma,hnb,rfl⟩ := hf
  exact point_eq hk hQ hL hm hma hnb
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ (center n k))).symm
    (Nat.div_mul_cancel (Nat.gcd_dvd_right (center m k) _)).symm he

/-- 对固定分母和一组剩余类，所有高度只检验这个点。 -/
def passes (Q q k a b j : ℕ) : Prop :=
  let w := point Q q k a b
  label Q q k a b w.1 w.2 ∧ envelope w.1 w.2 k ∧
    ∀ t ∈ ThinCover.twin k, ThinTest.atCell w.1 w.2 k t.1 (j + t.2)

variable {j : ℕ}

theorem passes_iff (hk : 3 ≤ k) (hQ : 18 * (k - 1) ^ 4 ≤ Q)
    (hL : Nat.lcmUpto (k - 1) ∣ Q) (hj : j + 2 ≤ k) :
    passes Q q k a b j ↔
      ∃ m n, label Q q k a b m n ∧ lcmInterval m k = lcmInterval n k := by
  constructor
  · intro h
    exact ⟨_,_,h.1,(ThinTest.twin (by omega) h.1.1 h.2.1 hj).mp h.2.2⟩
  · rintro ⟨m,n,hf,he⟩
    have hu := envelope_of_eq (by omega) hf.1 he
    unfold passes
    rw [labeled_point hk hQ hL hf he]
    exact ⟨hf,hu,(ThinTest.twin (by omega) hf.1 hu hj).mpr he⟩

theorem all_denominators (hk : 3 ≤ k) (hQ : 18 * (k - 1) ^ 4 ≤ Q)
    (hL : Nat.lcmUpto (k - 1) ∣ Q) (hj : j + 2 ≤ k) :
    (∀ m n, n + k ≤ m → lcmInterval m k ≠ lcmInterval n k) ↔
      ∀ a < Q, ∀ b < Q, ∀ q > 0, ¬ passes Q q k a b j := by
  constructor
  · intro he a _ b _ q _ h
    obtain ⟨m,n,hf,ht⟩ := (passes_iff hk hQ hL hj).mp h
    exact he m n hf.1 ht
  · intro he m n hm ht
    have hp : 0 < Q := by
      have := pow_pos (by omega : 0 < k - 1) 4
      omega
    apply he (m % Q) (Nat.mod_lt _ hp) (n % Q) (Nat.mod_lt _ hp) _ (denominator_pos m n k)
    apply (passes_iff hk hQ hL hj).mpr
    exact ⟨m,n,⟨hm,(Nat.mod_modEq m Q).symm,(Nat.mod_modEq n Q).symm,rfl⟩,ht⟩

/-- 由整数根读出的分母若还原到另一个点，则每一对相邻列都至少一格失败。 -/
theorem root_reject (hk : 3 ≤ k) (hQ : 18 * (k - 1) ^ 4 ≤ Q)
    (hL : Nat.lcmUpto (k - 1) ∣ Q) (hj : j + 2 ≤ k)
    {w : Observation k} {z : ℤ} (hz : w.admissible z)
    (hf : label Q q k a b (w.leftStart z) (w.rightStart z))
    (hbad : point Q q k a b ≠ (w.leftStart z, w.rightStart z)) :
    ∃ t ∈ ThinCover.twin k, ¬ ThinTest.atRoot w z t.1 (j + t.2) := by
  have hn : ¬ ThinTest.twinPass w z j := by
    intro h
    have h₂ : 2 ≤ k := by omega
    exact hbad (labeled_point hk hQ hL hf
      ((w.joint_windows_iff h₂ hz).mp ((ThinTest.root_iff_joint h₂ hz hj).mp h)))
  simpa [ThinTest.twinPass] using hn

end Erdos677.Ray
