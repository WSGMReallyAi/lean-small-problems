module

public import LeanSmallProblems.Erdos677.PrimalDivisor

/-! # 两个整数子式与正反对角线 -/

@[expose] public section
namespace Erdos677.PrimalWindow
open PrimalAxis PrimalBend
variable {R : Type*} [CommRing R] {C d n a b c N x y : R}

def side (C a b c N : R) := C * (a + b + c) - 3 * N

def diagonal (C d n a b c N x y : R) :=
  first C d n a b c N x y - second C d n a b c N x y

theorem expand (C d n a b c N x y : R) :
    diagonal C d n a b c N x y =
      d * (x + y) * side C a b c N - (y - x) * (n * C * (a - c)) := by
  unfold diagonal side first second left right mid
  ring

theorem reflect (C d n a b c N x y : R) :
    diagonal C d n a (-b) c N (-x) y =
      first C d n a b c N x y + second C d n a b c N x y ∧
    quad C d n a (-b) c N = quad C d n a b c N ∧
    a * (-x) ^ 2 + (-b) * (-x) * y + c * y ^ 2 = a * x ^ 2 + b * x * y + c * y ^ 2 := by
  unfold diagonal first second mid quad
  refine ⟨?_,?_,?_⟩ <;> ring

theorem diagonal_dvd {G : R} (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hd : G ∣ x - y) (hc : G ∣ 3 * y ^ 2 - C) (d n : R) :
    G ∣ diagonal C d n a b c N x y := by
  have hv : G ∣ side C a b c N := by
    rw [show side C a b c N = (3 * y ^ 2 - C) * (-(a + b + c)) -
        (x - y) * (3 * (a * (x + y) + b * y)) by unfold side; rw [hN]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hd _)
  rw [expand]
  exact dvd_sub (dvd_mul_of_dvd_right hv _)
    (dvd_mul_of_dvd_left (by rw [← neg_sub]; exact dvd_neg.mpr hd) _)

theorem two_windows {G H : R} (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hm : G ∣ x - y) (hp : H ∣ x + y) (hc : G ∣ 3 * y ^ 2 - C)
    (hc' : H ∣ 3 * y ^ 2 - C) (d n : R) :
    G ∣ first C d n a b c N x y - second C d n a b c N x y ∧
    H ∣ first C d n a b c N x y + second C d n a b c N x y := by
  obtain ⟨hf,_,hn⟩ := reflect C d n a b c N x y
  rw [← hf]
  exact ⟨diagonal_dvd hN hm hc d n,diagonal_dvd (hN.trans hn.symm)
    (by rw [show -x - y = -(x + y) by ring]; exact dvd_neg.mpr hp) hc' d n⟩

theorem common {C d n a b c N x y g : ℤ} (hq : quad C d n a b c N = 0)
    (hx : g ∣ x) (hy : g ∣ y) :
    C * g ∣ first C d n a b c N x y ∧ C * g ∣ second C d n a b c N x y := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := PrimalDivisor.pair_dvd hq p q
  unfold first second at *
  exact ⟨⟨u,by linear_combination g * hu⟩,⟨v,by linear_combination g * hv⟩⟩

theorem center (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2) (n C : R) :
    2 * n * (3 * (x ^ 2 + y ^ 2) - 2 * C) * N =
      -n * ((x + y) ^ 2 * side C a b c N + (y - x) ^ 2 * side C a (-b) c N) +
      2 * (x + y) * ((y - x) * (n * C * (a - c))) := by
  unfold side
  linear_combination -4 * C * n * hN

theorem cone (C d n a b c N : R) :
    quad C d n a b c N =
      d * (2 * n - d) * side C a b c N * side C a (-b) c N -
      (n * C * (a - c)) ^ 2 + 3 * d * n * (side C a b c N + side C a (-b) c N) * N := by
  unfold quad side
  ring

end Erdos677.PrimalWindow
