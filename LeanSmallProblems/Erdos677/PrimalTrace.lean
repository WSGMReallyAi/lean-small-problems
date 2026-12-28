module

public import LeanSmallProblems.Erdos677.PrimalDivisor

/-!
# 由任意一行给出的互反四次式

该恒等式在任意交换环成立。两个方向误差的乘积消掉一阶大项，
再用迹误差与中心误差控制余项。
-/

@[expose] public section
namespace Erdos677.PrimalTrace
open PrimalAxis PrimalBend PrimalDivisor
variable {R : Type*} [CommRing R] {u j h x y D E : R}

def det (u j h : R) := u * h - j ^ 2
def defect (u j h t : R) := t * (u + h) - (t ^ 2 + 1) * j

def reciprocal (B D E t : R) :=
  B * (t ^ 2 - 1) ^ 2 - 6 * t * (t * D - E) * (D - t * E)

def lower (B D E s : R) := B * (s ^ 2 - 4) + 6 * D * E * s - 6 * (D ^ 2 + E ^ 2)

theorem degree_two (B D E t s : R) (hs : t * s = t ^ 2 + 1) :
    reciprocal B D E t = t ^ 2 * lower B D E s := by
  unfold reciprocal lower
  linear_combination -(B * (t * s + t ^ 2 + 1) + 6 * D * E * t) * hs

theorem trace (C d n a b c N t : R) :
    defect (left C d n a c N) (mid C d b) (right C d n a c N) t =
    d * traceError C a b c N t := by
  rw [trace_id]
  unfold defect left right mid
  ring

theorem determinant (hD : D = u * y - j * x) (hE : E = j * y - h * x) :
    det u j h * y = h * D - j * E := by
  unfold det
  linear_combination -h * hD + j * hE

theorem transfer (C t : R) (hD : D = u * y - j * x) (hE : E = j * y - h * x) :
    reciprocal (C * det u j h) D E t =
      (C * (t ^ 2 - 1) - 6 * t * y * (t * y - x)) * (t ^ 2 - 1) * det u j h -
      6 * t * (y * defect u j h t * (D - t * E) +
        (t * y - x) * (j - t * h) * (t * D - E)) := by
  rw [hD,hE]
  unfold reciprocal defect det
  ring

theorem normalize (C u j h D E t : R) :
    reciprocal (C * det (C * u) (C * j) (C * h)) (C * D) (C * E) t =
      C ^ 2 * reciprocal (C * det u j h) D E t := by
  unfold reciprocal det
  ring

theorem primitive {C d n a b c N : ℤ} (hq : quad C d n a b c N = 0) :
    ∃ u j h : ℤ, left C d n a c N = C * u ∧ mid C d b = C * j ∧
    right C d n a c N = C * h := by
  obtain ⟨z,hz⟩ := content hq
  unfold left mid right
  exact ⟨d * (a + c) - z - n * (a - c), -d * b, d * (a + c) - z + n * (a - c),
    by linear_combination -hz,by ring,by linear_combination -hz⟩

end Erdos677.PrimalTrace
