module

public import LeanSmallProblems.Erdos677.PacketScales

/-!
# 从格点作投影

约化方向的分母和公因数互补。高度比较用作明确的实数假设。
对过格的光滑二次曲线则直接在整数上得到双侧界，无需高度比较。
-/

@[expose] public section
namespace Erdos677.CellProjection

/-- 第一坐标较大时，作剪切再约分后得到的分母。 -/
theorem projection {x y : ℕ} (hx : 0 < x) (l : ℕ) :
    Nat.gcd (x + l * y) y = Nat.gcd x y ∧
    Nat.gcd x y * ((x + l * y) / Nat.gcd (x + l * y) y) = x + l * y ∧
    Nat.Coprime ((x + l * y) / Nat.gcd (x + l * y) y)
      (y / Nat.gcd (x + l * y) y) := by
  have hp : 0 < x + l * y := by omega
  have he := Nat.gcd_add_mul_right_left y x l
  refine ⟨he, ?_, Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hp)⟩
  rw [← he]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

/-- 假设投影高度之差有界，读出精确的重数主项和误差。
这里 d 为总次数，e = d - r 是投影次数。 -/
theorem weight_from_heights {h w H d e r E J : ℝ} (hd : 0 < d) (he : 0 < e)
    (hr : r = d - e) (hr₀ : 0 ≤ r) (hclose : |h - H| ≤ J)
    (hcomp : |h / d - (h - w) / e| ≤ E) :
    |w - (r / d) * H| ≤ e * E + r / d * J := by
  have hde : w - r / d * H = e * (h / d - (h - w) / e) + r / d * (h - H) := by
    rw [hr]
    field_simp
    ring
  rw [hde]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg (div_nonneg hr₀ hd.le)]
  exact add_le_add (mul_le_mul_of_nonneg_left hcomp he.le)
    (mul_le_mul_of_nonneg_left hclose (div_nonneg hr₀ hd.le))

/-- 原格上的完整公因数给出投影高度所需的减项。 -/
theorem log_den {x y : ℕ} (hx : 0 < x) (l : ℕ) :
    Real.log (↑((x + l * y) / Nat.gcd (x + l * y) y) : ℝ) =
    Real.log (↑(x + l * y) : ℝ) - Real.log (Nat.gcd x y : ℝ) := by
  obtain ⟨_, he, _⟩ := projection (y := y) hx l
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ hx
  have hq : 0 < (x + l * y) / Nat.gcd (x + l * y) y := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at he
    omega
  have he' := congrArg (fun z : ℕ ↦ Real.log (z : ℝ)) he
  simp only [Nat.cast_mul, Real.log_mul (by positivity : (Nat.gcd x y : ℝ) ≠ 0)
    (by positivity : (↑((x + l * y) / Nat.gcd (x + l * y) y) : ℝ) ≠ 0)] at he'
  linarith

def quad (a b c x y : ℤ) := a * x ^ 2 + b * x * y + c * y ^ 2

/-- 格为原点，曲线为二次齐次项加一次项。 -/
theorem reduce {a b c l h g u v : ℤ} (hg : g ≠ 0)
    (hp : quad a b c (g * u) (g * v) + l * (g * u) + h * (g * v) = 0) :
    g * quad a b c u v + (l * u + h * v) = 0 := by
  apply mul_left_cancel₀ hg
  unfold quad at *
  linear_combination hp

/-- 在切线方向取二次项，得到两个坐标共同使用的整数。 -/
theorem two_coordinates {a b c l h g u v : ℤ}
    (he : g * quad a b c u v + (l * u + h * v) = 0) :
    quad a b c h (-l) * u ^ 2 =
      quad a b c u v * (h ^ 2 + g * ((b * h - c * l) * u + c * h * v)) ∧
    quad a b c h (-l) * v ^ 2 =
      quad a b c u v * (l ^ 2 + g * ((b * l - a * h) * v + a * l * u)) := by
  unfold quad at *
  constructor
  · linear_combination -((b * h - c * l) * u + c * h * v) * he
  · linear_combination -((b * l - a * h) * v + a * l * u) * he

/-- 原始方向处的二次项整除切线方向处的二次项。 -/
theorem direction_dvd {a b c l h g : ℤ} {u v : ℕ} (hc : u.Coprime v)
    (he : g * quad a b c u v + (l * u + h * v) = 0) :
    quad a b c u v ∣ quad a b c h (-l) := by
  obtain ⟨hu, hv⟩ := two_coordinates he
  have h₁ := Int.natAbs_dvd_natAbs.mpr (dvd_of_mul_right_eq _ hu.symm)
  have h₂ := Int.natAbs_dvd_natAbs.mpr (dvd_of_mul_right_eq _ hv.symm)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h₁ h₂
  have ht := Nat.dvd_gcd h₁ h₂
  rw [Nat.gcd_mul_left, (hc.pow 2 2).gcd_eq_one, mul_one] at ht
  exact Int.natAbs_dvd_natAbs.mp ht

private theorem coord_bound {b c l h g u v B : ℤ} (hg : 1 ≤ g) (hu : 1 ≤ u)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hB : 0 ≤ B)
    (hb : |b| ≤ B) (hc : |c| ≤ B) (hl : |l| ≤ B) (hh : |h| ≤ B) :
    |h ^ 2 + g * ((b * h - c * l) * u + c * h * v)| ≤ 4 * B ^ 2 * g * u := by
  have h₁ : |b * h - c * l| ≤ B * B + B * B := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    gcongr
  have h₂ : |(b * h - c * l) * u + c * h * v| ≤ (B * B + B * B) * u + B * B * u := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (by omega : 0 ≤ u)]
    gcongr
  apply (abs_add_le _ _).trans
  rw [abs_pow, abs_mul, abs_of_nonneg (by omega : 0 ≤ g)]
  calc
    _ ≤ B ^ 2 + g * ((B * B + B * B) * u + B * B * u) := by gcongr
    _ ≤ B ^ 2 * (g * u) + g * ((B * B + B * B) * u + B * B * u) := by
      exact add_le_add_left (le_mul_of_one_le_right (sq_nonneg _)
        (one_le_mul_of_one_le_of_one_le hg hu)) _
    _ = _ := by ring

/-- 约化方向大小和公因数可相互控制。 -/
theorem reduced_bounds {a b c l h g u v B : ℤ} (hg : 1 ≤ g) (hu : 1 ≤ u)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hB : 0 ≤ B)
    (hb : |b| ≤ B) (hc : |c| ≤ B) (hl : |l| ≤ B) (hh : |h| ≤ B)
    (hne : quad a b c h (-l) ≠ 0) (hd : quad a b c u v ∣ quad a b c h (-l))
    (he : g * quad a b c u v + (l * u + h * v) = 0) :
    u ≤ 4 * B ^ 2 * g ∧ g ≤ 2 * B * u := by
  have hq : quad a b c u v ≠ 0 := by
    intro hq
    rw [hq, zero_dvd_iff] at hd
    exact hne hd
  have hd' : |quad a b c u v| ≤ |quad a b c h (-l)| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hd)
  constructor
  · have h₁ := congrArg abs (two_coordinates he).1
    rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_mul] at h₁
    have h₂ : |quad a b c h (-l)| * u ^ 2 ≤ |quad a b c h (-l)| * (4 * B ^ 2 * g * u) := by
      rw [h₁]
      exact mul_le_mul hd' (coord_bound hg hu hv hvu hB hb hc hl hh) (abs_nonneg _) (abs_nonneg _)
    have ht := le_of_mul_le_mul_left h₂ (abs_pos.mpr hne)
    rw [sq u] at ht
    exact le_of_mul_le_mul_right ht (by omega)
  · calc
      g ≤ g * |quad a b c u v| :=
        le_mul_of_one_le_right (by omega) (Int.one_le_abs hq)
      _ = |l * u + h * v| := by
        rw [← abs_of_nonneg (by omega : 0 ≤ g), ← abs_mul, eq_neg_of_add_eq_zero_left he, abs_neg]
      _ ≤ |l * u| + |h * v| := abs_add_le _ _
      _ ≤ B * u + B * u := by
        rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (by omega : 0 ≤ u)]
        gcongr
      _ = _ := by ring

/-- 两个同在光滑二次曲线上的整数点，相减后坐标为 x,y。
最大坐标 x 与公因数平方至多相差给定的系数因子。 -/
theorem conic_cell {a b c l h : ℤ} {x y B : ℕ} (hx : 0 < x) (hy : y ≤ x)
    (hb : |b| ≤ B) (hc : |c| ≤ B) (hl : |l| ≤ B) (hh : |h| ≤ B)
    (hne : quad a b c h (-l) ≠ 0)
    (hp : quad a b c x y + l * x + h * y = 0) :
    x ≤ 4 * B ^ 2 * Nat.gcd x y ^ 2 ∧ Nat.gcd x y ^ 2 ≤ 2 * B * x := by
  let g := Nat.gcd x y
  let u := x / g
  let v := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hu : g * u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : g * v = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hpos : 1 ≤ u := by
    by_contra! h
    have : u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [this, mul_zero] at hu
    omega
  have hvu : v ≤ u := Nat.div_le_div_right hy
  have he : (g : ℤ) * quad a b c u v + (l * u + h * v) = 0 := by
    apply reduce (by positivity)
    rw [← Nat.cast_mul, ← Nat.cast_mul, hu, hv]
    exact hp
  have hd := direction_dvd (Nat.coprime_div_gcd_div_gcd hg) he
  have hfg := reduced_bounds (by omega : (1 : ℤ) ≤ g) (by omega : (1 : ℤ) ≤ u)
    (by positivity : (0 : ℤ) ≤ v) (by omega) (by positivity) hb hc hl hh hne hd he
  have h₁ : u ≤ 4 * B ^ 2 * g := by exact_mod_cast hfg.1
  have h₂ : g ≤ 2 * B * u := by exact_mod_cast hfg.2
  change x ≤ 4 * B ^ 2 * g ^ 2 ∧ g ^ 2 ≤ 2 * B * x
  rw [← hu]
  constructor
  · convert Nat.mul_le_mul_left g h₁ using 1
    ring
  · convert Nat.mul_le_mul_left g h₂ using 1 <;> ring

/-- 只要求区间分离时，同一张表可同时出现许多对数占比约为 1/d 的格。
这里不假定最小公倍数相等。 -/
theorem power_grid {N k d t : ℕ} (hd : 0 < d) (hk : k ≤ N) (ht : t ^ d + t < k) :
    let m := N ^ d + N - k
    let n := N ^ d - k
    let z := (k - (t ^ d + t), k - t ^ d)
    n + k ≤ m ∧ z ∈ Packets.grid k ∧ Packets.cell m n z = N - t := by
  have hN := Nat.le_self_pow hd.ne' N
  dsimp only
  refine ⟨by omega, Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr (by omega),
    Finset.mem_Ioc.mpr (by omega)⟩, ?_⟩
  unfold Packets.cell
  dsimp only
  rw [show N ^ d + N - k + (k - (t ^ d + t)) = (N - t) + (N ^ d - t ^ d) by omega,
    show N ^ d - k + (k - t ^ d) = N ^ d - t ^ d by omega,
    Nat.gcd_add_self_left, Nat.gcd_eq_left (Nat.sub_dvd_pow_sub_pow _ _ _)]

/-- 同样只要求区间分离，末格可实现任意幂次之比 r/d。 -/
theorem power_corner {N k d r : ℕ} (hr : 0 < r) (hd : r ≤ d) (hk : k ≤ N) :
    let m := N ^ d + N ^ r - k
    let n := N ^ d - k
    n + k ≤ m ∧ Packets.cell m n (k,k) = N ^ r := by
  have hN := Nat.le_self_pow (show d ≠ 0 by omega) N
  have hR := Nat.le_self_pow hr.ne' N
  dsimp only
  refine ⟨by omega, ?_⟩
  simp only [Packets.cell, Nat.sub_add_cancel (show k ≤ N ^ d + N ^ r by omega),
    Nat.sub_add_cancel (show k ≤ N ^ d by omega)]
  rw [add_comm, Nat.gcd_add_self_left, Nat.gcd_eq_left (Nat.pow_dvd_pow _ hd)]

end Erdos677.CellProjection
