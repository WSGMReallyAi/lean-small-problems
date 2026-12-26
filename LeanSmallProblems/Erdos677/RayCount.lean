module

public import LeanSmallProblems.Erdos677.RayHigh
public import LeanSmallProblems.Erdos677.PeriodGap

/-!
# 分母加倍区间中的统一计数

只比较中心幂界。以最小分母的方向为基准，交叉行列式可区分全部既约分数。
分子和分母随 T 增长，所需整数区间的长度只取决于 k 和中心公因数下界。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset RatioGap Period

variable {k A B p q p' q' H T g c : ℕ}

/-- 任意高度的中心幂界在减小共同尺度后仍成立。 -/
theorem descend (hg : 0 < g) (hH : H ≤ g)
    (h : SquareBounds (p * g) (q * g) A B k) :
    SquareBounds (p * H) (q * H) A B k := by
  have hg' := pow_pos (pow_pos hg 2) k
  constructor
  · have hu := Nat.mul_le_mul_right ((H ^ 2) ^ k) h.1
    apply Nat.le_of_mul_le_mul_right _ hg'
    simp only [mul_pow,mul_assoc,mul_comm,mul_left_comm] at hu ⊢
    exact hu
  · have hw : ((q * H) ^ 2 - (k - 1) ^ 2) * g ^ 2 ≤
        ((q * g) ^ 2 - (k - 1) ^ 2) * H ^ 2 := by
      rw [Nat.sub_mul,Nat.sub_mul,mul_pow,mul_pow q g,mul_right_comm (q ^ 2)]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 2)) _
    have hv := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hw k)
    rw [mul_pow,mul_pow (_ - _) (H ^ 2),← mul_assoc,← mul_assoc B] at hv
    apply Nat.le_of_mul_le_mul_right _ hg'
    apply hv.trans
    apply (Nat.mul_le_mul_right _ h.2).trans
    exact le_of_eq (by ring)

def viable (k A B T H : ℕ) (u : ℕ × ℕ) : Prop :=
  T ≤ u.2 ∧ u.2 < 2 * T ∧ u.1.Coprime u.2 ∧
  u.2 ≤ u.1 ∧ u.1 ≤ 4 * u.2 ∧
  SquareBounds (u.1 * H) (u.2 * H) (A ^ 2) (B ^ 2) k

/-- 此检验只读取两个整数、系数、区间及共同尺度下界。 -/
theorem viable_of_envelope {m n : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (he : envelope m n k)
    (hH : H ≤ (center m k).gcd (center n k))
    (hl : T ≤ denominator m n k) (hu : denominator m n k < 2 * T) :
    viable k (coef n m k) (coef m n k) T H
      (center m k / (center m k).gcd (center n k), denominator m n k) := by
  have hg := Nat.gcd_pos_of_pos_left (center n k)
    (show 0 < center m k by unfold center; omega)
  have hx := Nat.div_mul_cancel (Nat.gcd_dvd_left (center m k) (center n k))
  have hy := Nat.div_mul_cancel (Nat.gcd_dvd_right (center m k) (center n k))
  refine ⟨hl,hu,Nat.coprime_div_gcd_div_gcd hg,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hg
    dsimp [denominator]
    rw [hx,hy]
    unfold center
    omega
  · apply Nat.le_of_mul_le_mul_right _ hg
    dsimp [denominator]
    rw [mul_assoc,hx,hy]
    exact envelope_four hk he
  · apply descend hg hH
    dsimp [denominator]
    rw [hx,hy]
    exact he.1.2

private lemma det_ineq (hk : 0 < k) (ha : 0 < A) (hH : 0 < H)
    (h : viable k A B T H (p, q)) (h' : viable k A B T H (p', q'))
    (hc : q' ≤ c * q) :
    p' * q ≤ p * q' + (4 * c * (k - 1) ^ 2) / (H ^ 2) := by
  obtain ⟨h₁,h₂,_,_,_,hs⟩ := h
  obtain ⟨h₃,_,_,h₄,h₅,hs'⟩ := h'
  dsimp only at h₁ h₂ h₃ h₄ h₅ hs hs'
  have hu := cross_le hk (pow_pos ha 2) hs hs'
  have hv : (p' * q) ^ 2 * H ^ 2 ≤ (p * q') ^ 2 * H ^ 2 + p' ^ 2 * (k - 1) ^ 2 := by
    rw [Nat.mul_sub] at hu
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hH 2)
    linarith only [Nat.sub_le_iff_le_add.mp hu]
  have hq : 0 < p' * q := Nat.mul_pos (by omega) (by omega)
  by_cases hd : p' * q ≤ p * q'
  · exact hd.trans (Nat.le_add_right _ _)
  obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hd)
  have hl : d * H ^ 2 ≤ 4 * c * (k - 1) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hq
    have hw := Nat.mul_le_mul_right (p' * (k - 1) ^ 2)
      (h₅.trans (Nat.mul_le_mul_left 4 hc))
    have hi : p * q' ≤ p' * q := by omega
    have hj := Nat.mul_le_mul_right (p * q' * H ^ 2) hi
    linarith only [hw,hj,hv,congrArg (fun x ↦ x * (p' * q) * H ^ 2) he]
  have := (Nat.le_div_iff_mul_le (pow_pos hH 2)).mpr hl
  omega

/-- 同一系数对下，分母加倍区间内通过幂界的全部既约分数个数与 T 无关。
不要求它们有相同剩余类，也不要求提供任何实际碰撞。 -/
theorem count (hk : 0 < k) (ha : 0 < A) (hH : 0 < H) (S : Finset (ℕ × ℕ))
    (hs : ∀ u ∈ S, viable k A B T H u) :
    S.card ≤ 8 * (k - 1) ^ 2 / H ^ 2 + 4 * (k - 1) ^ 2 / H ^ 2 + 1 := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨u,hu,hmin⟩ := S.exists_min_image Prod.snd hn
  have h := hs u hu
  have ht := h.1
  have hh := h.2.1
  have hc := h.2.2.1.symm.gcd_eq_one
  have hq : 0 < u.2 := by omega
  let L := 4 * (k - 1) ^ 2 / H ^ 2
  let R := 8 * (k - 1) ^ 2 / H ^ 2
  let f (v : ℕ × ℕ) := v.1 * u.2 + L - u.1 * v.2
  have hmin' (v) (hv : v ∈ S) : u.1 * v.2 ≤ v.1 * u.2 + L := by
    have hw : u.2 ≤ 1 * v.2 := by simpa using hmin v hv
    exact det_ineq hk ha hH (hs v hv) h hw
  change S.card ≤ R + L + 1
  rw [← card_range (R + L + 1)]
  apply card_le_card_of_injOn f
  · intro v hv
    have hw : v.2 ≤ 2 * u.2 := by have := (hs v hv).2.1; omega
    have hd : v.1 * u.2 ≤ u.1 * v.2 + R := det_ineq hk ha hH h (hs v hv) hw
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.sub_le_iff_le_add.mpr (by omega))
  · intro v hv w hw he
    have h₁ := hmin' v hv
    have h₂ := hmin' w hw
    unfold f at he
    have hi : u.1 * v.2 + w.1 * u.2 = u.1 * w.2 + v.1 * u.2 := by omega
    have hm : v.2 ≡ w.2 [MOD u.2] := by
      apply Nat.ModEq.cancel_left_of_coprime hc
      unfold Nat.ModEq
      simpa only [Nat.add_mul_mod_self_right] using congrArg (· % u.2) hi
    have hv' := (hs v hv).2.1
    have hw' := (hs w hw).2.1
    have h₃ := hmin v hv
    have h₄ := hmin w hw
    have he₂ := Nat.le_antisymm (hm.le_of_lt_add (by omega)) (hm.symm.le_of_lt_add (by omega))
    rw [he₂] at hi
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hi).symm) he₂

theorem at_most_one (hk : 0 < k) (ha : 0 < A) (hH : 8 * (k - 1) ^ 2 < H ^ 2)
    (S : Finset (ℕ × ℕ)) (hs : ∀ u ∈ S, viable k A B T H u) :
    S.card ≤ 1 := by
  have hh : 0 < H := Nat.pos_of_ne_zero (by intro e; simp [e] at hH)
  simpa only [Nat.div_eq_of_lt hH,Nat.div_eq_of_lt (by omega : 4 * (k - 1) ^ 2 < H ^ 2),
    zero_add] using count hk ha hh S hs


def direction (k : ℕ) (u : ℕ × ℕ) :=
  (center u.1 k / (center u.1 k).gcd (center u.2 k), denominator u.1 u.2 k)

private lemma equal_direction {m n m' n' : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (hr : coef m n k * coef n' m' k = coef m' n' k * coef n m k)
    (hd : direction k (m, n) = direction k (m', n')) : (m, n) = (m', n') := by
  have hp := cross_of_ratio he he' hr
  let c := (center m k).gcd (center n k)
  let c' := (center m' k).gcd (center n' k)
  let d := direction k (m', n')
  have hx : d.1 * c = center m k := by
    unfold d; rw [← hd]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hy : d.2 * c = center n k := by
    unfold d; rw [← hd]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hx' : d.1 * c' = center m' k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hy' : d.2 * c' = center n' k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hs : center m k * center n' k = center m' k * center n k := by
    rw [← hx,← hy,← hx',← hy']; ring
  rcases lt_trichotomy n n' with ht|rfl|ht
  · exact ((RatioGap.strict hk hm hm' ht hp).ne hs).elim
  · have := Nat.eq_of_mul_eq_mul_right (show 0 < center n k by unfold center; omega) hs
    unfold center at this
    exact Prod.ext (by dsimp; omega) rfl
  · exact ((RatioGap.strict hk hm' hm ht hp.symm).ne hs.symm).elim

/-- 直接限制起点对数，无高度上界，且不要求候选属于同一对剩余类。 -/
theorem collision_count (hk : 2 ≤ k) (ha : 0 < A) (hH : 0 < H) (S : Finset (ℕ × ℕ))
    (hs : ∀ u ∈ S, u.2 + k ≤ u.1 ∧ lcmInterval u.1 k = lcmInterval u.2 k ∧
      coef u.2 u.1 k = A ∧ coef u.1 u.2 k = B ∧
      H ≤ (center u.1 k).gcd (center u.2 k) ∧
      T ≤ denominator u.1 u.2 k ∧ denominator u.1 u.2 k < 2 * T) :
    S.card ≤ 8 * (k - 1) ^ 2 / H ^ 2 + 4 * (k - 1) ^ 2 / H ^ 2 + 1 := by
  have hi : Set.InjOn (direction k) (S : Set (ℕ × ℕ)) := by
    intro u hu v hv hd
    obtain ⟨hm,he,h₁,h₂,_⟩ := hs u hu
    obtain ⟨hm',he',h₁',h₂',_⟩ := hs v hv
    exact equal_direction hk hm hm' he he' (by rw [h₁,h₂,h₁',h₂']) hd
  rw [← card_image_iff.mpr hi]
  apply count (B := B) (T := T) (by omega : 0 < k) ha hH
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  obtain ⟨hm,he,hA,hB,hg,hl,hr⟩ := hs u hu
  rw [← hA,← hB]
  exact viable_of_envelope (by omega) hm (envelope_of_eq (by omega) hm he) hg hl hr

end Erdos677.Ray
