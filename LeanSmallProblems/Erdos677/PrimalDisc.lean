module

public import LeanSmallProblems.Erdos677.PrimalWindow

/-!
# 和或差为零给出的整平方

用中心等式消去读数后只剩二元二次型。这里不假定二次型行的任一系数非零。
-/

@[expose] public section
namespace Erdos677.PrimalDisc
open PrimalAxis PrimalBend PrimalWindow

variable {R : Type*} [CommRing R] {C d n a b c N x y : R}

def cross (C d n x y : R) :=
  3 * (n + d) * (x + y) ^ 2 + 3 * (n - d) * (y - x) ^ 2 - 4 * C * (2 * n - d)
def lead (C d n x y : R) :=
  (x + y) ^ 2 * (3 * d * (x + y) ^ 2 + 3 * (n - d) * (y - x) ^ 2 - 4 * C * d)
def rad (d n x y : R) :=
  (15 * x * y) ^ 2 - 30 * (n * (x ^ 2 + y ^ 2) + d * x * y) + (2 * n - d) ^ 2

theorem reduce {A B w : R}
    (he : 2 * n * (3 * (x ^ 2 + y ^ 2) - 2 * C) * N =
      -n * ((x + y) ^ 2 * A + (y - x) ^ 2 * B) + 2 * (x + y) * ((y - x) * w))
    (hq : d * (2 * n - d) * A * B - w ^ 2 + 3 * d * n * (A + B) * N = 0)
    (hl : d * (x + y) * A = (y - x) * w) :
    d * (lead C d n x y * A ^ 2 - cross C d n x y * A * ((y - x) ^ 2 * B) +
      3 * n * ((y - x) ^ 2 * B) ^ 2) = 0 := by
  unfold lead cross
  linear_combination
    3 * d * (y - x) ^ 2 * (A + B) * he -
    2 * (y - x) ^ 2 * (3 * (x ^ 2 + y ^ 2) - 2 * C) * hq +
    (2 * (3 * (x ^ 2 + y ^ 2) - 2 * C) * (d * (x + y) * A + (y - x) * w) -
      6 * d * (y - x) ^ 2 * (A + B) * (x + y)) * hl

theorem disc (h : n - d = 5 * C) (x y : R) :
    cross C d n x y ^ 2 - 12 * n * lead C d n x y = (4 * C) ^ 2 * rad d n x y := by
  rw [show n = 5 * C + d by linear_combination h]
  unfold cross lead rad
  ring

theorem complete {A Z : R} (h : n - d = 5 * C)
    (hq : lead C d n x y * A ^ 2 - cross C d n x y * A * Z + 3 * n * Z ^ 2 = 0) :
    (cross C d n x y * A - 6 * n * Z) ^ 2 = (4 * C * A) ^ 2 * rad d n x y := by
  linear_combination A ^ 2 * disc h x y + 12 * n * hq

theorem integer_root {z u v : ℤ} (hu : u ≠ 0) (h : z ^ 2 = u ^ 2 * v) :
    ∃ l : ℤ, l ^ 2 = v := by
  have hd : u ^ 2 ∣ z ^ 2 := ⟨v,h⟩
  obtain ⟨l,rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  rw [mul_pow] at h
  exact ⟨l,mul_left_cancel₀ (pow_ne_zero 2 hu) h⟩

theorem square {C d n a b c N x y : ℤ} (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (h : n - d = 5 * C) (hy : y - x ≠ 0) (hs : 3 * (x ^ 2 + y ^ 2) - 2 * C ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hq : quad C d n a b c N = 0) (hl : diagonal C d n a b c N x y = 0) :
    ∃ l : ℤ, l ^ 2 = rad d n x y := by
  rw [expand] at hl
  rw [cone] at hq
  have he := center hN n C
  have hr := (mul_eq_zero.mp (reduce he hq (sub_eq_zero.mp hl))).resolve_left hd
  have ha : side C a b c N ≠ 0 := by
    intro ha
    rw [ha] at hr hl he
    have hz : side C a (-b) c N = 0 := by
      simpa [hy,hn] using hr
    have hw : n * C * (a - c) = 0 := by simpa [hy] using hl
    rw [hz, hw] at he
    have hz' : N = 0 := by
      apply (mul_eq_zero.mp (show 2 * n * (3 * (x ^ 2 + y ^ 2) - 2 * C) * N = 0
        by simpa using he)).resolve_left
      exact mul_ne_zero (mul_ne_zero (by decide) hn) hs
    have hw' := (mul_eq_zero.mp hw).resolve_left (mul_ne_zero hn hC)
    unfold side at ha hz
    rw [hz'] at ha hz
    have h₁ : a + b + c = 0 := by simpa [hC] using ha
    have h₂ : a + -b + c = 0 := by simpa [hC] using hz
    exact hrow (by omega)
  exact integer_root (mul_ne_zero (mul_ne_zero (by decide) hC) ha) (complete h hr)

end Erdos677.PrimalDisc
