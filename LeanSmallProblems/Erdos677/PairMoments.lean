module

public import LeanSmallProblems.Erdos677.PellPlane

/-!
# 两点乘积的归一化与极限消元

把两份完全相同的乘积比交叉相乘。一对正负号用同一个系数公式。
最后两个极限多项式没有共同根，给出显式 Bézout 证书。
-/

@[expose] public section
namespace Erdos677.PairMoments

variable {a b m j d g w e t : ℝ}

/-- a、b 为交叉配对的一组中心。另一组对应同时取负 d、e。 -/
theorem factor (hab : 2 * a * b = m * (j + d))
    (hs : 2 * (a ^ 2 + b ^ 2) = m * ((g + d) * j + w - e)) :
    4 * (a ^ 2 - m * t) * (b ^ 2 - m * t) =
      m ^ 2 * (j ^ 2 + (-2 * g * t + 2 * d * (1 - t)) * j +
        (d ^ 2 + 4 * t ^ 2 - 2 * w * t + 2 * e * t)) := by
  linear_combination (2 * a * b + m * (j + d)) * hab - 2 * m * t * hs

/-- 半对数差的二阶项。平均后一次矩为 1，仅需再读取二次矩。 -/
theorem second (g d w e t : ℝ) :
    let A (d : ℝ) := -2 * g * t + 2 * d * (1 - t)
    let B (d e : ℝ) := d ^ 2 + 4 * t ^ 2 - 2 * w * t + 2 * e * t
    ((B d e - A d ^ 2 / 2) - (B (-d) (-e) - A (-d) ^ 2 / 2)) / 2 =
      2 * e * t + 4 * d * g * (t - t ^ 2) := by
  dsimp only
  ring

/-- 归一化五阶与六阶极限多项式之间的无公共根证书。 -/
theorem bezout (u : ℝ) :
    (83168918777 * u + 191599394760) * (683 * u ^ 2 - 102 * u - 5400) -
    (537915091 * u + 1415428950) * (105601 * u ^ 2 - 50364 * u - 738720) =
    10968942240000 := by
  ring

/-- 消去三、四阶给出的参数后，五、六阶不可能同时为零。 -/
theorem incompatible {u v : ℝ} (h4 : 695 * u - 36 * v - 1980 = 0)
    (h5 : 14650 * u ^ 2 + 390447 * u * v - 153000 * u - 18468 * v ^ 2 -
      916380 * v + 172800 = 0)
    (h6 : 3115225 * u ^ 2 + 20788746 * u * v - 18738600 * u - 900072 * v ^ 2 -
      40516200 * v + 11696400 = 0) : False := by
  have hv : v = 695 * u / 36 - 55 := by linarith
  rw [hv] at h5 h6
  have ha : 683 * u ^ 2 - 102 * u - 5400 = 0 := by linarith
  have hb : 105601 * u ^ 2 - 50364 * u - 738720 = 0 := by linarith
  have h := bezout u
  rw [ha, hb] at h
  norm_num at h

end Erdos677.PairMoments
