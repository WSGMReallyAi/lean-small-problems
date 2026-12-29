module

public import LeanSmallProblems.Erdos677.OrderLoss

/-!
# 有界相对高度下全表大小最终失败

先给对数误差的有限判据。再用 Mathlib 的最小公倍数素数定理，
对任意给定 C 同时处理 y ≤ Ck 的全部起点。
-/

@[expose] public section
namespace Erdos677.OrderLimit
open OrderLoss

variable {x y k a b C : ℕ}

noncomputable def psi (n : ℕ) := Real.log (Nat.lcmUpto n)

lemma pos (n : ℕ) : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n

lemma logCost (hk : 0 < k)
    (h : k * Nat.lcmUpto (y + k) * Nat.lcmUpto b ≤
      Nat.lcmUpto k * Nat.lcmUpto y * Nat.lcmUpto a) :
    psi (y + k) + psi b ≤ psi k + psi y + psi a := by
  have h₀ : Nat.lcmUpto (y + k) * Nat.lcmUpto b ≤
      Nat.lcmUpto k * Nat.lcmUpto y * Nat.lcmUpto a :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hk)).trans h
  have hh := Real.log_le_log (mul_pos (pos (y + k)) (pos b))
    (show (Nat.lcmUpto (y + k) : ℝ) * Nat.lcmUpto b ≤
      Nat.lcmUpto k * (Nat.lcmUpto y : ℝ) * Nat.lcmUpto a by exact_mod_cast h₀)
  rw [Real.log_mul (pos _).ne' (pos _).ne',
    Real.log_mul (mul_pos (pos _) (pos _)).ne' (pos _).ne',
    Real.log_mul (pos _).ne' (pos _).ne'] at hh
  exact hh

def scale (C : ℕ) := 8 * (2 * C + 1)

lemma length (hk : scale C ≤ k) (hu : y ≤ C * k) {n : ℕ}
    (hn : n * k ≤ 2 * y) (h : 4 * (n + 1) * a + k < 4 * (n + 1) * (b + 1)) :
    scale C * a + k < scale C * b := by
  unfold scale at *
  have hl : n ≤ 2 * C :=
    Nat.le_of_mul_le_mul_right (by nlinarith : n * k ≤ (2 * C) * k) (by omega)
  have hab : a < b + 1 := Nat.lt_of_mul_lt_mul_left (by
    exact lt_of_le_of_lt (Nat.le_add_right _ _) h)
  nlinarith [Nat.mul_le_mul_right (b + 1 - a) hl,
    congrArg (· * n) (Nat.sub_add_cancel hab.le),
    congrArg (· * (2 * C)) (Nat.sub_add_cancel hab.le)]

theorem exclude (hk : scale C ≤ k) (hm : x + k ≤ y) (hu : y ≤ C * k)
    {δ : ℝ} (hd : 0 < δ) (hc : δ * (2 * C + 4 : ℝ) * scale C ≤ 1)
    (h : ∀ m : ℕ, k ≤ 2 * m + 1 → m ≤ y + k → |psi m - m| ≤ δ * m) :
    ¬ budget x y k := by
  intro hs
  have hk' : 2 ≤ k := by unfold scale at hk; omega
  obtain ⟨n,a,b,_,hn,ha,ha',hb,hb',hw,he⟩ := slice hk' (by omega : k ≤ y)
  have hlog := logCost (by omega : 0 < k)
    (cost (by omega) hm hs (by omega : 0 < a) (by omega : 0 < b) he)
  have h₁ := (abs_le.mp (h (y + k) (by omega) (by omega))).1
  have h₂ := (abs_le.mp (h b hb (by omega))).1
  have h₃ := (abs_le.mp (h k (by omega) (by omega))).2
  have h₄ := (abs_le.mp (h y (by omega) (by omega))).2
  have h₅ := (abs_le.mp (h a ha (by omega))).2
  push_cast at h₁
  have hr : (b:ℝ) - a ≤ δ * ((2 * C + 4 : ℝ) * k) := by
    have hsum : (2:ℝ) * y + 2 * k + a + b ≤ (2 * C + 4 : ℝ) * k := by
      exact_mod_cast (show 2 * y + 2 * k + a + b ≤ (2 * C + 4) * k by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hsum hd.le]
  have hw' : (scale C : ℝ) * a + k < (scale C : ℝ) * b := by
    exact_mod_cast length hk hu hn hw
  nlinarith only [hw',mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (scale C))]

lemma uniformLog {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, |psi n - n| ≤ δ * n := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp Nat.tendsto_log_lcmUpto_div_atTop δ hd
  refine ⟨N + 1,?_⟩
  intro n hn
  have hh := hN n (by omega)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq,abs_lt] at hh
  change -(δ) < psi n / n - 1 ∧ psi n / n - 1 < δ at hh
  have h₁ := (lt_div_iff₀ hp).mp (show -δ + 1 < psi n / n by linarith)
  have h₂ := (div_lt_iff₀ hp).mp (show psi n / n < δ + 1 by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem bounded (C : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x y : ℕ, x + k ≤ y → y ≤ C * k → ¬ budget x y k := by
  have hp : 0 < scale C := by unfold scale; omega
  let δ := 1 / ((2 * C + 4 : ℝ) * scale C)
  have hd : 0 < δ := by unfold δ; positivity
  have hc : δ * (2 * C + 4 : ℝ) * scale C ≤ 1 := by
    rw [mul_assoc]; unfold δ; rw [one_div,inv_mul_cancel₀ (by positivity)]
  obtain ⟨N,hN⟩ := uniformLog hd
  refine ⟨max (scale C) (2 * N),?_⟩
  intro k hk x y hm hu
  apply exclude (by omega) hm hu hd hc
  exact fun m h₁ _ => hN _ (by omega)

end Erdos677.OrderLimit
