module

public import LeanSmallProblems.Erdos677.PrimalTrace

/-! # 在 Q = 0 上保留两个子式，消去中心，得到共享 j 的平方约束 -/

@[expose] public section
namespace Erdos677.PrimalPell
open PrimalAxis PrimalBend PrimalTrace
variable {R : Type*} [CommRing R] {C d n a b c N x y u j h D E : R}

theorem coeff (hq : quad C d n a b c N = 0)
    (hu : u = left C d n a c N) (hj : j = mid C d b) (hh : h = right C d n a c N) :
    2 * d * n * (u + h) * C * a = d * h ^ 2 + (2 * n - d) * j ^ 2 ∧
    2 * d * n * (u + h) * C * c = d * u ^ 2 + (2 * n - d) * j ^ 2 ∧
    6 * d * n * (u + h) * N = -(n - d) * (u - h) ^ 2 - 2 * (2 * n - d) * det u j h := by
  rw [hu,hj,hh]
  unfold left right mid det
  unfold quad at hq
  refine ⟨?_,?_,?_⟩
  · linear_combination d * hq
  · linear_combination d * hq
  · linear_combination 2 * d * hq

theorem balance (hq : quad C d n a b c N = 0)
    (hu : u = left C d n a c N) (hj : j = mid C d b) (hh : h = right C d n a c N)
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hD : D = u * y - j * x) (hE : E = j * y - h * x) :
    C * (n - d) * (u - h) ^ 2 + 2 * C * (2 * n - d) * det u j h +
      3 * d * (D ^ 2 + E ^ 2) = 6 * (n - d) * j * (x * D - y * E) := by
  obtain ⟨ha,hc,hr⟩ := coeff hq hu hj hh
  have hb : j = -d * C * b := hj
  rw [hD,hE]
  linear_combination
    C * hr - 6 * d * n * (u + h) * C * hN - 3 * x ^ 2 * ha - 3 * y ^ 2 * hc -
    6 * n * (u + h) * x * y * hb

def scale (C r D E : R) := 2 * C * r + 3 * (D ^ 2 + E ^ 2)
def slope (C r D E : R) := (4 * C * r + 6 * D ^ 2) * (4 * C * r + 6 * E ^ 2)

theorem eliminate (hD : D = u * y - j * x) (hE : E = j * y - h * x)
    (hb : C * (n - d) * (u - h) ^ 2 + 2 * C * (2 * n - d) * det u j h +
      3 * d * (D ^ 2 + E ^ 2) = 6 * (n - d) * j * (x * D - y * E)) :
    (n - d) * (C * det u j h * (u + h) ^ 2 + 6 * j * (u + h) * D * E) =
      (2 * (n - d) * j ^ 2 - d * det u j h) * scale C (det u j h) D E := by
  have hl : det u j h * x = j * D - u * E := by
    unfold det
    rw [hD,hE]
    ring
  have hr := determinant hD hE
  unfold scale
  unfold det at *
  linear_combination (u * h - j ^ 2) * hb + 6 * (n - d) * j * D * hl -
    6 * (n - d) * j * E * hr

theorem squares [IsDomain R] {s r : R} (hC : C ≠ 0) (hn : n - d = 5 * C)
    (he : (n - d) * (C * r * s ^ 2 + 6 * j * s * D * E) =
      (2 * (n - d) * j ^ 2 - d * r) * scale C r D E) :
    5 * (2 * C * r * s + 6 * D * E * j) ^ 2 + 4 * d * r ^ 2 * scale C r D E =
      5 * slope C r D E * j ^ 2 := by
  rw [hn] at he
  unfold scale at he
  unfold slope scale
  apply mul_left_cancel₀ hC
  linear_combination 4 * C * r * he

theorem companion (u j h : R) :
    (u + h) ^ 2 - 4 * j ^ 2 = (u - h) ^ 2 + 4 * det u j h := by
  unfold det
  ring

end Erdos677.PrimalPell
