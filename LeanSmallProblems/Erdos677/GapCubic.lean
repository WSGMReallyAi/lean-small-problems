module

public import LeanSmallProblems.Erdos677.GapSeed

/-!
# 第二个位置的三次精度

令 t = k(x + 2)。前三个因子的积为 t³ - k²t，往后每乘一个 t + b，
一次和二次系数都非正。该符号阻止最后一次 Pell 平移保留三次精度。
-/

@[expose] public section
namespace Erdos677.GapCubic
open Period

variable {x d k a b s r u v C D t e : ℕ}

def center (k x : ℕ) := k * (x + 2)

def Shape (k n C D : ℕ) := ∀ x, center k x ^ 3 ∣
  k ^ n * prodI x n + (C * center k x + D * center k x ^ 2)

theorem shape (hk : 0 < k) (n : ℕ) (hn : 3 ≤ n) :
    ∃ C D, 0 < C ∧ Shape k n C D := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨k ^ 2, 0, by positivity, fun x => ⟨1, ?_⟩⟩
    simp only [center, prodI]
    ring
  | succ n hn ih =>
    obtain ⟨C, D, hC, h⟩ := ih
    let b := k * (n - 1)
    have hb : 0 < b := Nat.mul_pos hk (by omega)
    refine ⟨C * b, C + D * b, by positivity, ?_⟩
    intro x
    have hl : k * (x + n + 1) = center k x + b := by
      unfold center b
      rw [← mul_add, show x + 2 + (n - 1) = x + n + 1 by omega]
    apply (Nat.dvd_add_left (dvd_mul_right (center k x ^ 3) D)).mp
    rw [pow_succ k, prodI, show k ^ n * k * ((x + n + 1) * prodI x n) =
      k ^ n * prodI x n * (k * (x + n + 1)) by ring, hl]
    convert dvd_mul_of_dvd_left (h x) (center k x + b) using 1
    ring

lemma truncate (ht : t = a * d + e * v ^ 2) (hd : v ∣ d) (C D : ℕ) :
    C * t + D * t ^ 2 ≡ C * (a * d + e * v ^ 2) + D * (a ^ 2 * d ^ 2) [MOD v ^ 3] := by
  obtain ⟨j, rfl⟩ := hd
  rw [ht]
  apply Nat.ModEq.add_left
  apply Nat.ModEq.mul_left
  rw [show (a * (v * j) + e * v ^ 2) ^ 2 = a ^ 2 * (v * j) ^ 2 +
    v ^ 3 * (2 * a * j * e + e ^ 2 * v) by ring]
  simp

lemma reduced (h : Shape k k C D) (ht : center k x = a * d + e * v ^ 2) (hd : v ∣ d) :
    k ^ k * prodI x k + (C * (a * d + e * v ^ 2) + D * (a ^ 2 * d ^ 2)) ≡ 0 [MOD v ^ 3] := by
  have hv : v ∣ center k x := by
    rw [ht]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  exact ((truncate ht hd C D).symm.add_left _).trans
    ((pow_dvd_pow_of_dvd hv 3).trans (h x)).modEq_zero_nat

lemma cancel (hb : b = a + k) (hd : d = r * (u * v))
    (hc : a * (C * (b * d + e * v ^ 2) + D * (b ^ 2 * d ^ 2)) ≡
      b * (C * (a * d + e * v ^ 2) + D * (a ^ 2 * d ^ 2)) [MOD v ^ 3]) (hv : 0 < v) :
    k * C * e ≡ k * D * a * b * r ^ 2 * u ^ 2 [MOD v] := by
  apply Nat.ModEq.mul_left_cancel' (pow_ne_zero 2 hv.ne')
  rw [← pow_succ, show v ^ 2 * (k * D * a * b * r ^ 2 * u ^ 2) =
    k * D * a * b * d ^ 2 by rw [hd]; ring]
  let X := b * (C * (a * d + e * v ^ 2) + D * (a ^ 2 * d ^ 2))
  apply Nat.ModEq.add_left_cancel' X
  rw [add_comm X (v ^ 2 * _)]
  apply (hc.symm.add_left _).trans
  unfold X
  rw [hb]
  unfold Nat.ModEq
  congr 1
  ring

def bound (k a C D s r : ℕ) :=
  k * C * (s + k) * s + k * D * a * (a + k) * r ^ 2 * k

theorem obstruction (h : Shape k k C D) (hr : a * loss (x + d) k = (a + k) * loss x k)
    (hd : d = r * (u * v)) (hv : 0 < v)
    (ht : center k x = a * d + (s + k) * v ^ 2) (hs : s * u ^ 2 + k = (s + k) * v ^ 2)
    (hm : lcmInterval (x + d) k ≡ lcmInterval x k [MOD v ^ 3]) :
    v ∣ bound k a C D s r := by
  have hvd : v ∣ d := by rw [hd]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h₁ := (reduced h ht hvd).mul_left (a + k)
  have ht' : center k (x + d) = (a + k) * d + (s + k) * v ^ 2 := by
    unfold center at *
    linear_combination ht
  have h₂ := (reduced h ht' hvd).mul_left a
  rw [mul_add a, mul_zero] at h₂
  rw [mul_add (a + k), mul_zero] at h₁
  have hh : a * (k ^ k * prodI (x + d) k) ≡ (a + k) * (k ^ k * prodI x k) [MOD v ^ 3] := by
    rw [← recover, ← recover, mul_left_comm a, mul_left_comm (a + k), ← mul_assoc a, hr,
      ← mul_assoc (a + k)]
    exact (hm.mul_left _).mul_left _
  have hc := cancel rfl hd (Nat.ModEq.add_left_cancel hh (h₂.trans h₁.symm)) hv
  have hs' : s * u ^ 2 + k ≡ 0 [MOD v] := by
    rw [hs]
    exact (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _).modEq_zero_nat
  unfold bound
  apply Nat.modEq_zero_iff_dvd.mp
  apply ((hc.mul_right s).add_right _).trans
  rw [show k * D * a * (a + k) * r ^ 2 * u ^ 2 * s + k * D * a * (a + k) * r ^ 2 * k =
    k * D * a * (a + k) * r ^ 2 * (s * u ^ 2 + k) by ring]
  simpa only [mul_zero] using hs'.mul_left (k * D * a * (a + k) * r ^ 2)

theorem failure (hk : 0 < k) (hC : 0 < C) (h : Shape k k C D)
    (hr : a * loss (x + d) k = (a + k) * loss x k)
    (hd : d = r * (u * v)) (hs : 0 < s) (hv : bound k a C D s r < v)
    (ht : center k x = a * d + (s + k) * v ^ 2) (he : s * u ^ 2 + k = (s + k) * v ^ 2) :
    ¬ lcmInterval (x + d) k ≡ lcmInterval x k [MOD d ^ 3] := by
  intro hm
  have hvd : v ∣ d := by rw [hd]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hf := obstruction h hr hd (by omega) ht he (hm.of_dvd (pow_dvd_pow_of_dvd hvd 3))
  exact hv.not_ge (Nat.le_of_dvd (by unfold bound; positivity) hf)

end Erdos677.GapCubic
