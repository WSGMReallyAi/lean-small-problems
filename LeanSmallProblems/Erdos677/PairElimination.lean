module

public import LeanSmallProblems.Erdos677.PairMoments

/-!
# 同一乘积比的五阶与六阶消元

前两条仿射约束解出 v,w 后，五、六阶的分子均为 u 的二次式。
结式在 H = k² 处的符号由整段上的正系数恒等式给出。
-/

@[expose] public section
namespace Erdos677.PairElimination

def a (H : ℝ) := 683 * H ^ 3 - 421937 * H ^ 2 - 41843423 * H + 4591005797
def b (H : ℝ) := -102 * H ^ 3 + 3693978 * H ^ 2 - 66789378 * H - 6943806258
def c (H : ℝ) := -5400 * H ^ 3 - 7565400 * H ^ 2 + 353869560 * H - 1077864840
def d (H : ℝ) := 105601 * H ^ 4 - 72678304 * H ^ 3 - 7285336326 * H ^ 2
  + 949751464424 * H - 12960768201155
def e (H : ℝ) := -50364 * H ^ 4 + 579296016 * H ^ 3 - 10940929416 * H ^ 2
  - 1227519299376 * H + 18656255352420
def f (H : ℝ) := -738720 * H ^ 4 - 1131744960 * H ^ 3 + 65990557440 * H ^ 2
  - 831670182720 * H + 2131287357600

/-- x 为 k² - 81。 -/
def R (x : ℝ) :=
  52245 * x ^ 8 - 42436271 * x ^ 7 - 42885951232 * x ^ 6 - 9784173056352 * x ^ 5
  - 1579606137842816 * x ^ 4 - 155842280728140544 * x ^ 3 - 7174492280251668480 * x ^ 2
  - 102010024785540300800 * x + 802389134023049216000

theorem common_root {A B C D E F u : ℝ}
    (h : A * u ^ 2 + B * u + C = 0) (g : D * u ^ 2 + E * u + F = 0) :
    (A * F - C * D) ^ 2 - (A * E - B * D) * (B * F - C * E) = 0 := by
  have h1 : A * F - C * D = -u * (A * E - B * D) := by
    linear_combination A * g - D * h
  have h2 : B * F - C * E = u ^ 2 * (A * E - B * D) := by
    linear_combination B * g - E * h
  rw [h1, h2]
  ring

set_option maxHeartbeats 1600000 in
-- 两个次数分别为三和四的系数族相乘，展开并核对十四次整式。
theorem resultant (H : ℝ) :
    (a H * f H - c H * d H) ^ 2 -
    (a H * e H - b H * d H) * (b H * f H - c H * e H) =
    -6298560000 * (H - 25) ^ 2 * (H + 551) ^ 4 * R (H - 81) := by
  unfold a b c d e f R
  ring

theorem middle {x : ℝ} (hl : 19 ≤ x) (hr : x ≤ 1440) : R x < 0 := by
  have hx : 0 < x := by linarith
  have h := sub_nonneg.mpr hr
  have h' : 0 < 102010024785540300800 * x - 802389134023049216000 := by linarith
  have he : -R x =
      (1440 - x) * (52245 * x ^ 2 + 32796529 * x + 4341050528) * x ^ 5 +
      3533060296032 * x ^ 5 + 1579606137842816 * x ^ 4 + 155842280728140544 * x ^ 3 +
      7174492280251668480 * x ^ 2 + (102010024785540300800 * x - 802389134023049216000) := by
    unfold R
    ring
  apply neg_pos.mp
  rw [he]
  positivity

theorem upper {x : ℝ} (hx : 1519 ≤ x) : 0 < R x := by
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hx
  have he : R (1519 + y) =
      52245 * y ^ 8 + 592444969 * y ^ 7 + 2881235291685 * y ^ 6 + 7797423026561229 * y ^ 5 +
      12704470652101397499 * y ^ 4 + 12511214026406572674555 * y ^ 3 +
      6972880226293761998569047 * y ^ 2 + 1785320940180962845126794447 * y +
      74071428034552463762265510324 := by
    unfold R
    ring
  rw [he]
  positivity

theorem square_nonzero {k : ℕ} (hk : 9 ≤ k) : R ((k : ℝ) ^ 2 - 81) ≠ 0 := by
  rcases hk.eq_or_lt with rfl | hk'
  · norm_num [R]
  by_cases h : k ≤ 39
  · have h1 : (10 : ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    have h2 : (k : ℝ) ≤ 39 := by exact_mod_cast h
    exact (middle (x := (k : ℝ) ^ 2 - 81) (by nlinarith) (by nlinarith)).ne
  · have h1 : (40 : ℝ) ≤ k := by exact_mod_cast (show 40 ≤ k by omega)
    exact (upper (x := (k : ℝ) ^ 2 - 81) (by nlinarith)).ne'

/-- 两个有限长度的矩分子没有公共实根。 -/
theorem incompatible {k : ℕ} {u H : ℝ} (hk : 9 ≤ k) (hH : H = (k : ℝ) ^ 2)
    (h5 : a H * u ^ 2 + b H * u + c H = 0)
    (h6 : d H * u ^ 2 + e H * u + f H = 0) : False := by
  have he := common_root h5 h6
  rw [resultant, hH] at he
  have h1 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ^ 2 - 25 ≠ 0 := by nlinarith
  have h3 : (k : ℝ) ^ 2 + 551 ≠ 0 := by positivity
  have h4 := square_nonzero hk
  exact (show (-6298560000 : ℝ) * ((k : ℝ) ^ 2 - 25) ^ 2 * ((k : ℝ) ^ 2 + 551) ^ 4 *
    R ((k : ℝ) ^ 2 - 81) ≠ 0 by exact mul_ne_zero (by positivity) h4) he

/-- 低段由仿射约束和 v 的下界排除，高段统一用结式。 -/
theorem all_lengths {k : ℕ} {u v H : ℝ} (hk : 5 ≤ k) (hH : H = (k : ℝ) ^ 2)
    (hu : 0 ≤ u) (hv : 7 / 2 ≤ v)
    (ha : 36 * (H + 551) * v = 5 * ((139 * H - 10099) * u - 396 * H + 17676))
    (h5 : a H * u ^ 2 + b H * u + c H = 0)
    (h6 : d H * u ^ 2 + e H * u + f H = 0) : False := by
  by_cases h : 9 ≤ k
  · exact incompatible h hH h5 h6
  have h1 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
  have h3 : 25 ≤ H := by nlinarith
  have h4 : 139 * H ≤ 10099 := by nlinarith
  have ht := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h4) hu
  have hw := mul_le_mul_of_nonneg_left hv (show 0 ≤ H + 551 by linarith)
  linarith

end Erdos677.PairElimination
