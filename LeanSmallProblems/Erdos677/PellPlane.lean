module

public import LeanSmallProblems.Erdos677.PellConic

/-!
# 两条 Pell 方程在小整系数平面上的刚性

同一个二行二列变换把第一对坐标变成第二对。若系数足够小，
两个二次型在整个平面上成比例，故两个判别式同平方类。
-/

@[expose] public section
namespace Erdos677.PellPlane

variable {x X y Y N M p q d u v w t A B C : ℤ}

private theorem tiny (h : |x| < |X|) (hd : X ∣ x) : x = 0 := by
  obtain ⟨z, rfl⟩ := hd
  by_cases hz : z = 0
  · simp [hz]
  rw [abs_mul] at h
  have hz1 : 1 ≤ |z| := abs_pos.mpr hz
  exact False.elim (not_lt_of_ge (le_mul_of_one_le_right (abs_nonneg X) hz1) h)

/-- 只要第一对坐标有非零范数，一个足够小的线性关系就必是平凡关系。 -/
theorem no_line (hn : x ^ 2 - p * X ^ 2 = N) (hn0 : N ≠ 0)
    (h : B * x + C * X = 0) (hb : |B ^ 2 * N| < |X ^ 2|) :
    B = 0 ∧ C = 0 := by
  have h0 : X ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), abs_zero] at hb
    exact not_lt_of_ge (abs_nonneg _) hb
  have he : B ^ 2 * N = 0 := by
    apply tiny hb
    refine ⟨C ^ 2 - p * B ^ 2, ?_⟩
    linear_combination (B * x - C * X) * h - B ^ 2 * hn
  have hB : B = 0 := by
    by_contra hne
    exact mul_ne_zero (pow_ne_zero _ hne) hn0 he
  rw [hB, zero_mul, zero_add] at h
  exact ⟨hB, (mul_eq_zero.mp h).resolve_right h0⟩

/-- 平面上第二个型减去第一个型的倍数，结果带有因子 X。 -/
theorem difference (hn : x ^ 2 - p * X ^ 2 = N) (hm : y ^ 2 - q * Y ^ 2 = M)
    (hy : d * y = u * x + v * X) (hY : d * Y = w * x + t * X)
    (hA : A = u ^ 2 - q * w ^ 2) (hB : B = 2 * (u * v - q * w * t))
    (hC : C = v ^ 2 - q * t ^ 2 + p * A) :
    d ^ 2 * M - A * N = X * (B * x + C * X) := by
  rw [hC, hA, hB, ← hn, ← hm]
  linear_combination (d * y + u * x + v * X) * hy - q * (d * Y + w * x + t * X) * hY

/-- 两个显式严格不等式迫使 p、q 同平方类。 -/
theorem rigid (hn : x ^ 2 - p * X ^ 2 = N) (hm : y ^ 2 - q * Y ^ 2 = M)
    (hn0 : N ≠ 0) (hm0 : M ≠ 0) (hd : d ≠ 0)
    (hy : d * y = u * x + v * X) (hY : d * Y = w * x + t * X)
    (hA : A = u ^ 2 - q * w ^ 2) (hB : B = 2 * (u * v - q * w * t))
    (hC : C = v ^ 2 - q * t ^ 2 + p * A)
    (ha : |d ^ 2 * M - A * N| < |X|) (hb : |B ^ 2 * N| < |X ^ 2|) :
    A ≠ 0 ∧ B = 0 ∧ C = 0 ∧ p * A ^ 2 = q * (u * t - v * w) ^ 2 := by
  have he := difference hn hm hy hY hA hB hC
  have hz := tiny ha (dvd_of_mul_right_eq _ he.symm)
  have h0 : X ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) ha)
  have hl := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left h0
  obtain ⟨h1, h2⟩ := no_line hn hn0 hl hb
  have h3 : A ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero] at hz
    exact mul_ne_zero (pow_ne_zero _ hd) hm0 hz
  refine ⟨h3, h1, h2, ?_⟩
  have hu : u * v - q * w * t = 0 := by omega
  have hv : v ^ 2 - q * t ^ 2 + p * A = 0 := hC.symm.trans h2
  linear_combination A * hv - (v ^ 2 - q * t ^ 2) * hA - (u * v - q * w * t) * hu

/-- 由两点的外积同时产生两个线性关系，允许第一对坐标共线。 -/
theorem minors (x X y Y x' X' y' Y' : ℤ) :
    let d := x * X' - x' * X
    let u := y * X' - y' * X
    let v := x * y' - x' * y
    let w := Y * X' - Y' * X
    let t := x * Y' - x' * Y
    d * y = u * x + v * X ∧ d * Y = w * x + t * X := by
  dsimp only
  constructor <;> ring

/-- 两点比较的统一版本。第一投影退化时，两个中心的比例相同。 -/
theorem pair (hn : x ^ 2 - p * X ^ 2 = N) (hm : y ^ 2 - q * Y ^ 2 = M)
    (hn0 : N ≠ 0) (hm0 : M ≠ 0)
    (hy : d * y = u * x + v * X) (hY : d * Y = w * x + t * X)
    (hA : A = u ^ 2 - q * w ^ 2) (hB : B = 2 * (u * v - q * w * t))
    (ha : |d ^ 2 * M - A * N| < |X|) (hb : |B ^ 2 * N| < |X ^ 2|)
    (hw : |w ^ 2 * N| < |X ^ 2|) :
    w = 0 ∨ ∃ s : ℚ, s ^ 2 = (p : ℚ) * q := by
  by_cases hd : d = 0
  · rw [hd, zero_mul] at hY
    exact Or.inl (no_line hn hn0 hY.symm hw).1
  obtain ⟨h0, _, _, he⟩ := rigid hn hm hn0 hm0 hd hy hY hA hB rfl ha hb
  right
  refine ⟨(q : ℚ) * (u * (t : ℚ) - v * (w : ℚ)) / A, ?_⟩
  have h' : (p : ℚ) * A ^ 2 = q * (u * (t : ℚ) - v * (w : ℚ)) ^ 2 := by
    exact_mod_cast he
  have hne : (A : ℚ) ≠ 0 := by exact_mod_cast h0
  field_simp
  linear_combination -(q : ℚ) * h'

end Erdos677.PellPlane
