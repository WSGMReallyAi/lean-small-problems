module

public import LeanSmallProblems.Erdos677.PrimalAxis

/-!
# 最短行的两个误差和二次不变量

F 是沿斜率的二次型，W 是第二阶线性组合，B 是清掉斜率分母的读数误差。
两个整数子式的主项只需 F、W、B。二次式在 W 的方向上一阶项消失。
-/

@[expose] public section
namespace Erdos677.PrimalBend
open PrimalAxis
variable {R : Type*} [CommRing R]

def form (a b c r : R) := a * r ^ 2 + b * r + c
def bend (d n a b r : R) :=
  2 * n * r * (r ^ 2 + 1) * a + ((2 * n - d) * r ^ 2 + d) * b
def readError (C a b N r : R) := 6 * r * N + C * (2 * a * r + b) * (r ^ 2 - 1)
def traceError (C a b c N r : R) := 2 * C * r * form a b c r - readError C a b N r
def tilt (C d n a b c r : R) := C * (bend d n a b r - 2 * n * r * form a b c r)
def quad (C d n a b c N : R) :=
  C ^ 2 * (4 * n ^ 2 * a * c - d * (2 * n - d) * b ^ 2) -
    ((n - d) * C * (a + c) + 3 * d * N) ^ 2

theorem trace_id (C a b c N r : R) :
    traceError C a b c N r = 2 * r * (C * (a + c) - 3 * N) + C * b * (r ^ 2 + 1) := by
  unfold traceError form readError
  ring

theorem tilt_id (C d n a b c r : R) :
    tilt C d n a b c r = 2 * n * r * C * (a - c) - d * C * b * (r ^ 2 - 1) := by
  unfold tilt bend form
  ring

theorem left_id (C d n a b c N r : R) :
    2 * r * (left C d n a c N - r * mid C d b) =
      d * traceError C a b c N r - tilt C d n a b c r := by
  rw [trace_id,tilt_id]
  unfold left mid
  ring

theorem right_id (C d n a b c N r : R) :
    2 * (mid C d b - r * right C d n a c N) =
      -(d * traceError C a b c N r) - tilt C d n a b c r := by
  rw [trace_id,tilt_id]
  unfold right mid
  ring

theorem square_id (C d n a b c N r : R) :
    4 * r ^ 2 * quad C d n a b c N =
      -(8 * d * n * C ^ 2 * b * r * form a b c r) - tilt C d n a b c r ^ 2 +
      d * traceError C a b c N r *
        (4 * r * ((n - d) * C * (a + c) + 3 * d * N) + d * traceError C a b c N r) := by
  rw [trace_id,tilt_id]
  unfold quad form
  ring

theorem cone_id (C d n a b c N : R) :
    quad C d n a b c N =
      (n * C * (a + c)) ^ 2 - (n * C * (a - c)) ^ 2 -
      d * (2 * n - d) * (C * b) ^ 2 - ((n - d) * C * (a + c) + 3 * d * N) ^ 2 := by
  unfold quad
  ring

theorem small_pair (x y r u v w : R) :
    u * y - v * x = y * (u - r * v) + (r * y - x) * v ∧
    v * y - w * x = y * (v - r * w) + (r * y - x) * w := by
  constructor <;> ring

end Erdos677.PrimalBend
