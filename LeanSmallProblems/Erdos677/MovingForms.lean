module

public import LeanSmallProblems.Erdos677.MovingRadical

/-!
# 由两种固定次数的外部高度不等式限制两个平方读数

Moving 是显式前提，未将外部预印本加作公理。仅使用三个一次因子和两个二次因子。
-/

@[expose] public section
namespace Erdos677.MovingForms

open MovingRadical

def quad (A B C z : ℤ) := A * z ^ 2 + B * z + C
def lin (A B z : ℤ) := A * z + B
def w (A B : ℤ) := 1 + A.natAbs + B.natAbs
def W (A B C : ℤ) := w A B + C.natAbs

def cross (A B C D E F : ℤ) := (A * F - D * C) ^ 2 - (A * E - D * B) * (B * F - C * E)

def H₄ (A B C D E F : ℤ) := W A B C * W D E F
def H₃ (A B C D E F : ℤ) := w A B * w C D * w E F

/-- 外部输入只用于非零值。d 是有限根数，另加无穷远点。 -/
def Price (e d : ℕ) (H : ℕ) (z f : ℤ) : Prop :=
  f ≠ 0 → z.natAbs ^ (4 * d - 5) ≤ H ^ e * rad f.natAbs ^ 4

/-- 对应 Moving binary forms 的两个特例，未在本库中证明。 -/
structure Moving (e : ℕ) : Prop where
  three : ∀ A B C D E F z : ℤ, A ≠ 0 → C ≠ 0 → E ≠ 0 →
    A * D ≠ C * B → A * F ≠ E * B → C * F ≠ E * D →
    Price e 3 (H₃ A B C D E F) z (lin A B z * lin C D z * lin E F z)
  four : ∀ A B C D E F z : ℤ, A ≠ 0 → D ≠ 0 →
    B ^ 2 ≠ 4 * A * C → E ^ 2 ≠ 4 * D * F → cross A B C D E F ≠ 0 →
    Price e 4 (H₄ A B C D E F) z (quad A B C z * quad D E F z)

variable {A B C D E F z x y : ℤ} {e : ℕ}

private theorem small_lin (A B : ℤ) (hz : 1 ≤ z.natAbs) :
    (lin A B z).natAbs ≤ w A B * z.natAbs := by
  unfold lin w
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, add_mul, add_mul]
  exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ hz)

private theorem small_quad (A B C : ℤ) (hz : 1 ≤ z.natAbs) :
    (quad A B C z).natAbs ≤ W A B C * z.natAbs ^ 2 := by
  unfold quad W w
  rw [add_assoc]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_pow, add_assoc, add_assoc, add_mul, add_mul]
  have hu := Nat.mul_le_mul_left (B.natAbs + C.natAbs)
    (show z.natAbs ≤ z.natAbs ^ 2 by simpa using Nat.pow_le_pow_right hz (show 1 ≤ 2 by decide))
  have hb := Int.natAbs_add_le (B * z) C
  rw [Int.natAbs_mul] at hb
  rw [add_mul] at hu
  have h := Nat.le_mul_of_pos_right C.natAbs hz
  omega

private theorem large_lin (ha : A ≠ 0) (hz : w A B < z.natAbs) : lin A B z ≠ 0 := by
  intro h
  have h' := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left h)
  rw [Int.natAbs_mul, Int.natAbs_neg] at h'
  have := Nat.le_mul_of_pos_left z.natAbs (Int.natAbs_pos.mpr ha)
  unfold w at hz
  omega

private theorem large_quad (ha : A ≠ 0) (hz : W A B C < z.natAbs) : quad A B C z ≠ 0 := by
  intro h
  have h' : A * z ^ 2 = -(B * z + C) := by unfold quad at h; omega
  have hu := congrArg Int.natAbs h'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] at hu
  have ht : w B C < z.natAbs := by unfold W w at *; omega
  have he := small_lin B C (z := z) (by omega)
  have hl := Nat.le_mul_of_pos_left (z.natAbs ^ 2) (Int.natAbs_pos.mpr ha)
  have hf := Nat.mul_lt_mul_of_pos_right ht (show 0 < z.natAbs by omega)
  rw [← sq] at hf
  unfold lin at he
  omega

private theorem transfer {n d H : ℕ} {f : ℤ}
    (hd : 3 ≤ d) (hn : 0 < n) (hf : rad f.natAbs ^ 2 ≤ f.natAbs)
    (hu : f.natAbs ≤ H * n ^ d)
    (hp : n ^ (4 * d - 5) ≤ H ^ e * rad f.natAbs ^ 4) : n ≤ H ^ (e + 2) := by
  apply Nat.le_of_mul_le_mul_right (c := n ^ (2 * d)) _ (pow_pos hn _)
  calc
    _ = n ^ (2 * d + 1) := by rw [pow_succ, mul_comm]
    _ ≤ n ^ (4 * d - 5) := Nat.pow_le_pow_right hn (by omega)
    _ ≤ H ^ e * rad f.natAbs ^ 4 := hp
    _ = H ^ e * (rad f.natAbs ^ 2) ^ 2 := by ring
    _ ≤ H ^ e * (H * n ^ d) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hf.trans hu) _)
    _ = _ := by rw [pow_add, mul_pow, ← pow_mul, Nat.mul_comm d 2, mul_assoc]

private theorem prod3 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have ht := Nat.le_mul_of_pos_right (a * b) hc
  exact ⟨(Nat.le_mul_of_pos_right _ hb).trans ht, (Nat.le_mul_of_pos_left _ ha).trans ht,
    Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)⟩

private theorem pos_w (a b : ℤ) : 0 < w a b := by unfold w; omega
private theorem pos_W (a b c : ℤ) : 0 < W a b c := by unfold W w; omega

/-- 两个平方读数共享一个一次因子。 -/
theorem three_bound (hm : Moving e) (ha : A ≠ 0) (hc : C ≠ 0) (he : E ≠ 0)
    (h1 : A * D ≠ C * B) (h2 : A * F ≠ E * B) (h3 : C * F ≠ E * D)
    (hx : lin A B z * lin C D z = x ^ 2) (hy : lin A B z * lin E F z = y ^ 2) :
    z.natAbs ≤ H₃ A B C D E F ^ (e + 2) := by
  by_cases hs : z.natAbs ≤ H₃ A B C D E F
  · exact hs.trans (Nat.le_self_pow (by omega) _)
  have h := lt_of_not_ge hs
  have hz : 1 ≤ z.natAbs := by omega
  obtain ⟨hi,hj,hk⟩ := prod3 (pos_w A B) (pos_w C D) (pos_w E F)
  have hh := hm.three A B C D E F z ha hc he h1 h2 h3
  have hn := mul_ne_zero (mul_ne_zero (large_lin ha (lt_of_le_of_lt hi h))
    (large_lin hc (lt_of_le_of_lt hj h))) (large_lin he (lt_of_le_of_lt hk h))
  apply transfer (by decide : 3 ≤ 3) hz (rad_triple hx hy) _ (hh hn)
  rw [Int.natAbs_mul, Int.natAbs_mul]
  apply (Nat.mul_le_mul (Nat.mul_le_mul (small_lin A B hz) (small_lin C D hz))
    (small_lin E F hz)).trans
  unfold H₃
  exact le_of_eq (by ring)

/-- 两个互不共享根的平方读数。 -/
theorem four_bound (hm : Moving e) (ha : A ≠ 0) (hd : D ≠ 0)
    (h1 : B ^ 2 ≠ 4 * A * C) (h2 : E ^ 2 ≠ 4 * D * F) (h : cross A B C D E F ≠ 0)
    (hx : quad A B C z = x ^ 2) (hy : quad D E F z = y ^ 2) :
    z.natAbs ≤ H₄ A B C D E F ^ (e + 2) := by
  by_cases hs : z.natAbs ≤ H₄ A B C D E F
  · exact hs.trans (Nat.le_self_pow (by omega) _)
  have ht := lt_of_not_ge hs
  have hz : 1 ≤ z.natAbs := by omega
  have hh := hm.four A B C D E F z ha hd h1 h2 h
  have hn := mul_ne_zero
    (large_quad ha (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pos_W D E F)) ht))
    (large_quad hd (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pos_W A B C)) ht))
  have hr : rad (quad A B C z * quad D E F z).natAbs ^ 2 ≤
      (quad A B C z * quad D E F z).natAbs := by
    rw [hx, hy, ← mul_pow, Int.natAbs_pow]
    exact rad_sq _
  apply transfer (by decide : 3 ≤ 4) hz hr _ (hh hn)
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul (small_quad A B C hz) (small_quad D E F hz)).trans
  unfold H₄
  exact le_of_eq (by ring)

/-- 整系数的公共一次因子和两个余因子，保留缩放平方。 -/
theorem split_pair {u v : ℤ} (hu : u = A * E - D * B) (hv : v = A * F - D * C)
    (h : cross A B C D E F = 0) (t : ℤ) :
    lin u v t * lin (A * u) (B * u - A * v) t = u ^ 2 * quad A B C t ∧
    lin u v t * lin (D * u) (E * u - D * v) t = u ^ 2 * quad D E F t := by
  subst u v
  unfold lin quad
  unfold cross at h
  constructor
  · linear_combination -A * h
  · linear_combination -D * h

private theorem different {u v : ℤ} (hu : u ≠ 0) (hn : B ^ 2 ≠ 4 * A * C)
    (hh : u * v * B - A * v ^ 2 = u ^ 2 * C) : u * (B * u - A * v) ≠ A * u * v := by
  intro h
  apply hn
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  have hf : B * u = 2 * A * v := by
    apply mul_left_cancel₀ hu
    linear_combination h
  linear_combination (B * u - 2 * A * v) * hf + 4 * A * hh

def cost (A B C D E F : ℤ) : ℕ :=
  let u := A * E - D * B
  let v := A * F - D * C
  max (H₄ A B C D E F) (H₃ u v (A * u) (B * u - A * v) (D * u) (E * u - D * v))

/-- 只需两式不成比例，允许共享一个根。 -/
theorem pair_bound (hm : Moving e) (ha : A ≠ 0) (hd : D ≠ 0)
    (h1 : B ^ 2 ≠ 4 * A * C) (h2 : E ^ 2 ≠ 4 * D * F)
    (hne : A * E ≠ D * B ∨ A * F ≠ D * C)
    (hx : quad A B C z = x ^ 2) (hy : quad D E F z = y ^ 2) :
    z.natAbs ≤ cost A B C D E F ^ (e + 2) := by
  by_cases h : cross A B C D E F = 0
  · let u := A * E - D * B
    let v := A * F - D * C
    have hu : u ≠ 0 := by
      intro he
      change v ^ 2 - u * (B * F - C * E) = 0 at h
      rw [he, zero_mul, sub_zero] at h
      have hv := sq_eq_zero_iff.mp h
      unfold u at he
      unfold v at hv
      omega
    have h0 := split_pair (u := u) (v := v) rfl rfl h 0
    have hl : u * v * B - A * v ^ 2 = u ^ 2 * C := by
      unfold lin quad at h0
      linear_combination h0.1
    have hr : u * v * E - D * v ^ 2 = u ^ 2 * F := by
      unfold lin quad at h0
      linear_combination h0.2
    have h3 : A * u * (E * u - D * v) ≠ D * u * (B * u - A * v) := by
      rw [← sub_ne_zero, show A * u * (E * u - D * v) - D * u * (B * u - A * v) = u ^ 3
        by unfold u; ring]
      exact pow_ne_zero _ hu
    obtain ⟨h4,h5⟩ := split_pair (u := u) (v := v) rfl rfl h z
    rw [hx, ← mul_pow] at h4
    rw [hy, ← mul_pow] at h5
    exact (three_bound hm hu (mul_ne_zero ha hu) (mul_ne_zero hd hu)
      (different hu h1 hl) (different hu h2 hr) h3 h4 h5).trans
      (Nat.pow_le_pow_left (le_max_right _ _) _)
  · exact (four_bound hm ha hd h1 h2 h hx hy).trans (Nat.pow_le_pow_left (le_max_left _ _) _)

/-- 首项的积不是平方时，即使两式成比例，零值也由系数控制。 -/
theorem distinct_classes (hm : Moving e) (ha : A ≠ 0) (hd : D ≠ 0)
    (h1 : B ^ 2 ≠ 4 * A * C) (h2 : E ^ 2 ≠ 4 * D * F) (hns : ¬ IsSquare (A * D))
    (hx : quad A B C z = x ^ 2) (hy : quad D E F z = y ^ 2) :
    z.natAbs ≤ cost A B C D E F ^ (e + 2) := by
  by_cases hy0 : y = 0
  · have hw : z.natAbs ≤ W D E F := by
      by_contra! h
      exact large_quad hd h (by simp [hy,hy0])
    exact hw.trans (((Nat.le_mul_of_pos_left _ (pos_W A B C)).trans
      (le_max_left (H₄ A B C D E F) _)).trans (Nat.le_self_pow (by omega) _))
  apply pair_bound hm ha hd h1 h2 _ hx hy
  by_contra! h
  apply hns
  apply IsSquare.of_mul_right (pow_ne_zero 2 hy0) _ (IsSquare.sq y)
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨D * x, ?_⟩
  unfold quad at hx hy
  linear_combination D ^ 2 * hx - A * D * hy + D * z * h.1 + D * h.2

variable {a b c p q X Y S R K U V : ℤ}

private theorem nonzero_read (h : a * (S ^ 2 - D * X ^ 2) + b * S * X = U)
    (hp : p = b ^ 2 + 4 * a ^ 2 * D) (hx : X ≠ 0) (hn : ¬ IsSquare p) : U ≠ 0 := by
  intro he
  apply hn
  apply IsSquare.of_mul_right (pow_ne_zero 2 hx) _ (IsSquare.sq X)
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨2 * a * S + b * X, ?_⟩
  linear_combination X ^ 2 * hp - 4 * a * h - 4 * a * he

/-- 对原来的两条 Pell 读数应用统一引理。前提 Moving e 是唯一的外部高度输入。 -/
theorem pell_bound (hm : Moving e)
    (hs : a * (S ^ 2 - D * X ^ 2) + b * S * X = U)
    (hr : a * (R ^ 2 - D * Y ^ 2) + c * R * Y = V) (hk : R * Y - S * X = K)
    (hp : p = b ^ 2 + 4 * a ^ 2 * D) (hq : q = c ^ 2 + 4 * a ^ 2 * D)
    (ha : a ≠ 0) (hd : D ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0)
    (hnp : ¬ IsSquare p) (hnq : ¬ IsSquare q) (hn : ¬ IsSquare (p * q)) :
    (S * X).natAbs ≤
      cost p (-2 * b * U) (U ^ 2) q (2 * (q * K - c * V))
        (q * K ^ 2 - 2 * c * V * K + V ^ 2) ^ (e + 2) := by
  have hu := nonzero_read hs hp hx hnp
  have hv := nonzero_read hr hq hy hnq
  have hp0 : p ≠ 0 := by rintro rfl; exact hnp (by simp)
  have hq0 : q ≠ 0 := by rintro rfl; exact hnq (by simp)
  have h₁ : (-2 * b * U) ^ 2 ≠ 4 * p * U ^ 2 := by
    rw [← sub_ne_zero, hp, show (-2 * b * U) ^ 2 - 4 * (b ^ 2 + 4 * a ^ 2 * D) * U ^ 2 =
      -16 * a ^ 2 * D * U ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 ha)) hd)
      (pow_ne_zero 2 hu)
  have h₂ : (2 * (q * K - c * V)) ^ 2 ≠ 4 * q * (q * K ^ 2 - 2 * c * V * K + V ^ 2) := by
    rw [← sub_ne_zero, show (2 * (q * K - c * V)) ^ 2
        - 4 * q * (q * K ^ 2 - 2 * c * V * K + V ^ 2) =
      -16 * a ^ 2 * D * V ^ 2 by rw [hq]; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 ha)) hd)
      (pow_ne_zero 2 hv)
  apply distinct_classes (x := a * (S ^ 2 + D * X ^ 2)) (y := a * (R ^ 2 + D * Y ^ 2))
        hm hp0 hq0 h₁ h₂ hn
  · unfold quad
    rw [PellJoint.read_square hs hp]
    ring
  · unfold quad
    rw [PellJoint.read_square hr hq, show R * Y = S * X + K by omega]
    ring

end Erdos677.MovingForms
