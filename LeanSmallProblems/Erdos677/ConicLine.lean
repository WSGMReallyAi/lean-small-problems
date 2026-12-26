module

public import LeanSmallProblems.Erdos677.CenterProbe
public import Mathlib.Data.Int.Sqrt

/-!
# 两个中心的线性与二次条件

联立 uY − vX = E、rY² − sX² = C。整数根 z = rvY − suX 同时恢复两侧中心。
非退化时只需检查判别式的两个带符号整数根。退化时改用一次式。
-/

@[expose] public section
namespace Erdos677.RatioGap

variable {r s u v X Y E C z X₀ Y₀ Q : ℤ}

def quadLead (r s u v : ℤ) := r * v ^ 2 - s * u ^ 2

def quadDisc (r s u v E C : ℤ) := s * r * E ^ 2 + quadLead r s u v * C

/-- 不需要除法即可读出判别式的整数平方根，并得到两个反解等式。 -/
theorem conic_identity (hl : u * Y - v * X = E) (hc : r * Y ^ 2 - s * X ^ 2 = C) :
    (r * v * Y - s * u * X) ^ 2 = quadDisc r s u v E C ∧
    u * (r * v * Y - s * u * X) = quadLead r s u v * X + r * v * E ∧
    v * (r * v * Y - s * u * X) = quadLead r s u v * Y + s * u * E := by
  rw [← hl,← hc]
  unfold quadDisc quadLead
  exact ⟨by ring,by ring,by ring⟩

theorem conic_square (hl : u * Y - v * X = E) (hc : r * Y ^ 2 - s * X ^ 2 = C) :
    (quadLead r s u v * Y + s * u * E) ^ 2 = v ^ 2 * quadDisc r s u v E C := by
  obtain ⟨hd,_,hy⟩ := conic_identity hl hc
  rw [← hy,mul_pow,hd]

theorem conic_root (_hv : v ≠ 0) (hl : u * Y - v * X = E)
    (hc : r * Y ^ 2 - s * X ^ 2 = C) :
    ∃ z : ℤ, z ^ 2 = quadDisc r s u v E C ∧
      v * z = quadLead r s u v * Y + s * u * E :=
  let h := conic_identity hl hc
  ⟨_,h.1,h.2.2⟩

/-- 两个中心的剩余类同时限制同一个平方根。后两个同余保留首项系数的整除。 -/
theorem conic_residue (hl : u * Y - v * X = E) (hc : r * Y ^ 2 - s * X ^ 2 = C)
    (hx : X ≡ X₀ [ZMOD Q]) (hy : Y ≡ Y₀ [ZMOD Q]) :
    ∃ z : ℤ, z ^ 2 = quadDisc r s u v E C ∧
      z ≡ r * v * Y₀ - s * u * X₀ [ZMOD Q] ∧
      u * z ≡ quadLead r s u v * X₀ + r * v * E [ZMOD quadLead r s u v * Q] ∧
      v * z ≡ quadLead r s u v * Y₀ + s * u * E [ZMOD quadLead r s u v * Q] := by
  obtain ⟨hd,h₁,h₂⟩ := conic_identity hl hc
  refine ⟨_,hd,(hy.mul_left _).sub (hx.mul_left _),?_,?_⟩
  · rw [h₁]
    exact hx.mul_left'.add_right _
  · rw [h₂]
    exact hy.mul_left'.add_right _

/-- 首项为零时仍可用，不把平方等式误作充分条件。 -/
theorem conic_quadratic (hv : v ≠ 0) (hl : u * Y - v * X = E) :
    r * Y ^ 2 - s * X ^ 2 = C ↔
      quadLead r s u v * Y ^ 2 + 2 * s * u * E * Y = s * E ^ 2 + v ^ 2 * C := by
  rw [← mul_right_inj' (pow_ne_zero 2 hv),← hl]
  unfold quadLead
  constructor <;> intro h <;> linear_combination h

theorem conic_linear (hv : v ≠ 0) (hl : u * Y - v * X = E) (ha : quadLead r s u v = 0) :
    r * Y ^ 2 - s * X ^ 2 = C ↔ 2 * s * u * E * Y = s * E ^ 2 + v ^ 2 * C := by
  rw [conic_quadratic hv hl,ha,zero_mul,zero_add]

/-- 非退化时两个线性反解等式和判别式充分。 -/
theorem conic_restore (ha : quadLead r s u v ≠ 0) (hd : z ^ 2 = quadDisc r s u v E C)
    (hx : quadLead r s u v * X = u * z - r * v * E)
    (hy : quadLead r s u v * Y = v * z - s * u * E) :
    u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C := by
  constructor
  · apply mul_left_cancel₀ ha
    rw [mul_sub,mul_left_comm _ u,mul_left_comm _ v,hy,hx]
    unfold quadLead
    ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [mul_sub,mul_left_comm _ r,mul_left_comm _ s,← mul_pow,← mul_pow,hy,hx]
    unfold quadDisc quadLead at *
    linear_combination (r * v ^ 2 - s * u ^ 2) * hd

variable {P : ℤ → ℤ → Prop}

/-- 待检验的两个整数使用同一个分母。P 可包括任意联合限制。 -/
abbrev checkPair (P : ℤ → ℤ → Prop) (d x y : ℤ) : Prop :=
  d ∣ x ∧ d ∣ y ∧ P (x / d) (y / d)

private lemma check_iff {d x y : ℤ} (hd : d ≠ 0) :
    checkPair P d x y ↔ ∃ X Y, d * X = x ∧ d * Y = y ∧ P X Y := by
  constructor
  · rintro ⟨hx,hy,hp⟩
    exact ⟨_,_,Int.mul_ediv_cancel' hx,Int.mul_ediv_cancel' hy,hp⟩
  · rintro ⟨X,Y,rfl,rfl,hp⟩
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,by
      rwa [Int.mul_ediv_cancel_left _ hd,Int.mul_ediv_cancel_left _ hd]⟩

abbrev checkRoot (P : ℤ → ℤ → Prop) (r s u v E z : ℤ) : Prop :=
  checkPair P (quadLead r s u v) (u * z - r * v * E) (v * z - s * u * E)

/-- 首项非零时检查同一平方根的两个符号。 -/
theorem conic_nondegenerate (ha : quadLead r s u v ≠ 0) :
    (∃ X Y, u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C ∧ P X Y) ↔
      let D := quadDisc r s u v E C
      Int.sqrt D ^ 2 = D ∧
        (checkRoot P r s u v E (Int.sqrt D) ∨ checkRoot P r s u v E (-(Int.sqrt D))) := by
  dsimp only
  constructor
  · rintro ⟨X,Y,hl,hc,hp⟩
    obtain ⟨hd,hx,hy⟩ := conic_identity hl hc
    have hs : Int.sqrt (quadDisc r s u v E C) ^ 2 = quadDisc r s u v E C := by
      rw [sq,← Int.exists_mul_self]
      exact ⟨_,by rwa [← sq]⟩
    have ht : checkRoot P r s u v E (r * v * Y - s * u * X) :=
      (check_iff ha).mpr ⟨X,Y,by linarith only [hx],by linarith only [hy],hp⟩
    refine ⟨hs,?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans hs.symm) with h|h
    · left; rwa [h] at ht
    · right; rwa [h] at ht
  · rintro ⟨hs,ht⟩
    have aux (z : ℤ) (hz : z ^ 2 = quadDisc r s u v E C) (h : checkRoot P r s u v E z) :
        ∃ X Y, u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C ∧ P X Y := by
      obtain ⟨X,Y,hx,hy,hp⟩ := (check_iff ha).mp h
      obtain ⟨hl,hc⟩ := conic_restore ha hz hx hy
      exact ⟨X,Y,hl,hc,hp⟩
    exact ht.elim (aux _ hs) (aux _ ((neg_sq _).trans hs))

/-- 首项为零而一次项非零时只检查一个有理数对。 -/
theorem conic_degenerate (hv : v ≠ 0) (ha : quadLead r s u v = 0)
    (hb : 2 * s * u * E ≠ 0) :
    (∃ X Y, u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C ∧ P X Y) ↔
      let p := 2 * s * u * E
      let T := s * E ^ 2 + v ^ 2 * C
      checkPair P (v * p) (u * T - p * E) (v * T) := by
  dsimp only
  rw [check_iff (mul_ne_zero hv hb)]
  constructor
  · rintro ⟨X,Y,hl,hc,hp⟩
    have ht := (conic_linear hv hl ha).mp hc
    exact ⟨X,Y,by rw [← ht,← hl]; ring,by rw [← ht]; ring,hp⟩
  · rintro ⟨X,Y,hx,hy,hp⟩
    rw [mul_assoc] at hy
    have ht := mul_left_cancel₀ hv hy
    have hl : u * Y - v * X = E := by
      apply mul_left_cancel₀ hb
      linear_combination -hx + u * ht
    exact ⟨X,Y,hl,(conic_linear hv hl ha).mpr ht,hp⟩

/-- 一次项也消失时，常数项非零即排除。否则只剩原直线及附加条件。 -/
theorem conic_constant (hv : v ≠ 0) (ha : quadLead r s u v = 0)
    (hb : 2 * s * u * E = 0) :
    (∃ X Y, u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C ∧ P X Y) ↔
      s * E ^ 2 + v ^ 2 * C = 0 ∧ ∃ X Y, u * Y - v * X = E ∧ P X Y := by
  constructor
  · rintro ⟨X,Y,hl,hc,hp⟩
    exact ⟨by rw [← (conic_linear hv hl ha).mp hc,hb,zero_mul],X,Y,hl,hp⟩
  · rintro ⟨ht,X,Y,hl,hp⟩
    exact ⟨X,Y,hl,(conic_linear hv hl ha).mpr (by rw [hb,zero_mul,ht]),hp⟩

/-- 在方程不会退化成 0 = 0 时的有限检验。无需求解剩余类内的额外搜索问题。 -/
abbrev conicTest (P : ℤ → ℤ → Prop) (r s u v E C : ℤ) : Prop :=
  if quadLead r s u v = 0 then
    let p := 2 * s * u * E
    let T := s * E ^ 2 + v ^ 2 * C
    p ≠ 0 ∧ checkPair P (v * p) (u * T - p * E) (v * T)
  else
    let D := quadDisc r s u v E C
    Int.sqrt D ^ 2 = D ∧
      (checkRoot P r s u v E (Int.sqrt D) ∨ checkRoot P r s u v E (-(Int.sqrt D)))

theorem conic_criterion (P : ℤ → ℤ → Prop) (hv : v ≠ 0) (hc : C ≠ 0)
    (hru : r ≠ 0 ∨ u ≠ 0) :
    (∃ X Y, u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C ∧ P X Y) ↔
      conicTest P r s u v E C := by
  unfold conicTest
  split
  · rename_i ha
    dsimp only
    by_cases hb : 2 * s * u * E = 0
    · have hu : u ≠ 0 := by
        intro hu
        unfold quadLead at ha
        rw [hu,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at ha
        exact (mul_ne_zero (hru.resolve_right (not_not.mpr hu)) (pow_ne_zero 2 hv)) ha
      have h₀ : s * E ^ 2 = 0 := by
        rcases (mul_eq_zero.mp hb) with h|h
        · have hh := (mul_eq_zero.mp h).resolve_right hu
          rw [(mul_eq_zero.mp hh).resolve_left (by decide : (2 : ℤ) ≠ 0),zero_mul]
        · rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero]
      rw [conic_constant hv ha hb,h₀,zero_add]
      simp only [hb,mul_ne_zero (pow_ne_zero 2 hv) hc,false_and,ne_eq,not_true_eq_false]
    · rw [conic_degenerate hv ha hb]
      exact (and_iff_right hb).symm
  · rename_i ha
    exact conic_nondegenerate ha

/-- 由两倍中心恢复起点。只有在中心的奇偶及下界已检验时作逆运算。 -/
def uncenter (k : ℕ) (X : ℤ) := (X - k - 1).toNat / 2

theorem uncenter_center (m k : ℕ) : uncenter k (center m k) = m := by
  unfold uncenter center
  omega

theorem center_mod {m a k q : ℕ} :
    (center m k : ℤ) ≡ center a k [ZMOD ↑(2 * q : ℕ)] ↔ m ≡ a [MOD q] := by
  rw [Int.natCast_modEq_iff]
  constructor
  · intro h
    exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
      (Nat.ModEq.add_right_cancel' k (Nat.ModEq.add_right_cancel' 1 h))
  · intro h
    exact ((h.mul_left' 2).add_right k).add_right 1

theorem center_uncenter {k a q : ℕ} (hl : (k : ℤ) + 1 ≤ X)
    (hx : X ≡ center a k [ZMOD ↑(2 * q : ℕ)]) : (center (uncenter k X) k : ℤ) = X := by
  have hm : X ≡ center a k [ZMOD 2] := hx.of_dvd (by
    exact_mod_cast dvd_mul_right 2 q)
  unfold Int.ModEq at hm
  unfold center at *
  unfold uncenter
  push_cast at hm
  omega

/-- 代表元 a、b 只确定起点剩余类。W 可同时约束两侧起点。 -/
abbrev centerWindow (k q a b L H : ℕ) (W : ℕ → ℕ → Prop) (X Y : ℤ) : Prop :=
  X ≡ center a k [ZMOD ↑(2 * q : ℕ)] ∧ Y ≡ center b k [ZMOD ↑(2 * q : ℕ)] ∧
  (k : ℤ) + 1 ≤ Y ∧ Y + 2 * k ≤ X ∧ L ≤ Y ∧ Y ≤ H ∧ W (uncenter k X) (uncenter k Y)

/-- 两个区间起点满足全部指定条件的充要检验。上下限作用在左中心，
其余高度、间距及其他检验可放入 W。 -/
theorem center_conic_test (k q a b L H : ℕ) (W : ℕ → ℕ → Prop)
    (hv : v ≠ 0) (hc : C ≠ 0) (hru : r ≠ 0 ∨ u ≠ 0) :
    (∃ m n : ℕ, n + k ≤ m ∧ m ≡ a [MOD q] ∧ n ≡ b [MOD q] ∧
      L ≤ center n k ∧ center n k ≤ H ∧
      u * (center n k : ℤ) - v * (center m k : ℤ) = E ∧
      r * (center n k : ℤ) ^ 2 - s * (center m k : ℤ) ^ 2 = C ∧ W m n) ↔
      conicTest (centerWindow k q a b L H W) r s u v E C := by
  rw [← conic_criterion _ hv hc hru]
  constructor
  · rintro ⟨m,n,hm,hx,hy,hL,hH,hl,hc',hw⟩
    refine ⟨_,_,hl,hc',center_mod.mpr hx,center_mod.mpr hy,?_,?_,?_,?_,?_⟩
    · unfold center; omega
    · unfold center; omega
    · exact_mod_cast hL
    · exact_mod_cast hH
    · rwa [uncenter_center,uncenter_center]
  · rintro ⟨X,Y,hl,hc',hx,hy,hk,hm,hL,hH,hw⟩
    have h₁ := center_uncenter (by omega : (k : ℤ) + 1 ≤ X) hx
    have h₂ := center_uncenter hk hy
    refine ⟨_,_,?_,center_mod.mp (h₁.symm ▸ hx),center_mod.mp (h₂.symm ▸ hy),
      ?_,?_,?_,?_,hw⟩
    · unfold center at h₁ h₂
      omega
    · omega
    · omega
    · rwa [h₁,h₂]
    · rwa [h₁,h₂]

end Erdos677.RatioGap
