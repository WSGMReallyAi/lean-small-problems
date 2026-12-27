module

public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# 两个端点上任意整数线性形式的联合检验

第一个端点本原时，只需检验一个行列式。一般情形取两坐标和模数
三者的最大公因数，同时修正第二个端点和行列式的整除精度。
-/

@[expose] public section
namespace Erdos677.Ray

variable {A B C D M u v : ℤ}

/-- 给定两个端点模 M 成比例，所有线性形式的零同余都能传递。 -/
theorem wedge_of_proportional
    (ht : ∃ t : ℤ, M ∣ C - t * A ∧ M ∣ D - t * B) :
    ∀ u v : ℤ, M ∣ u * A + v * B → M ∣ u * C + v * D := by
  obtain ⟨t,hc,hd⟩ := ht
  intro u v h
  rw [show u * C + v * D = u * (C - t * A) + v * (D - t * B) + t * (u * A + v * B) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hd _))
    (dvd_mul_of_dvd_right h _)

/-- 任取 d 的贝祖表达，即可写出一个同时适用的比例。 -/
private theorem proportional_of_wedge_aux {d i j k : ℤ} (hd : d ≠ 0)
    (he : d = i * A + j * B + k * M)
    (hC : d ∣ C) (hD : d ∣ D) (hw : M * d ∣ A * D - B * C) :
    ∃ t : ℤ, M ∣ C - t * A ∧ M ∣ D - t * B := by
  obtain ⟨c,hc⟩ := hC
  obtain ⟨e,hf⟩ := hD
  obtain ⟨w,hw⟩ := hw
  refine ⟨i * c + j * e, ?_, ?_⟩
  · apply (mul_dvd_mul_iff_left hd).mp
    refine ⟨k * c - j * w, ?_⟩
    linear_combination C * he - j * hw + (i * A + k * M) * hc + j * A * hf
  · apply (mul_dvd_mul_iff_left hd).mp
    refine ⟨k * e + i * w, ?_⟩
    linear_combination D * he + i * hw + i * B * hc + (j * B + k * M) * hf

/-- 本原端点不要求模数非零。M = 0 时检验的是精确的线性等式。 -/
theorem wedge_iff (h : A.natAbs.gcd B.natAbs = 1) :
    M ∣ A * D - B * C ↔ ∀ u v : ℤ, M ∣ u * A + v * B → M ∣ u * C + v * D := by
  constructor
  · intro hw
    have he : (1 : ℤ) = A.gcdA B * A + A.gcdB B * B + 0 * M := by
      have hh := Int.gcd_eq_gcd_ab A B
      rw [Int.gcd_eq_natAbs, h, Int.natCast_one] at hh
      rw [zero_mul, add_zero, mul_comm _ A, mul_comm _ B]
      exact hh
    exact wedge_of_proportional (proportional_of_wedge_aux one_ne_zero he
      (one_dvd _) (one_dvd _) (by rwa [mul_one]))
  · intro hv
    have hh := hv (-B) A (by rw [neg_mul, mul_comm B A, neg_add_cancel]; exact dvd_zero _)
    rwa [neg_mul, add_comm, ← sub_eq_add_neg] at hh

/-- 需要保留的公共因子只由 A、B 和 M 决定。 -/
def wedgeContent (A B M : ℤ) : ℤ := Int.gcd (Int.gcd A B : ℤ) M

private theorem wedgeContent_spec (A B M : ℤ) :
    let d := wedgeContent A B M
    d ∣ A ∧ d ∣ B ∧ d ∣ M ∧ ∃ i j k : ℤ, d = i * A + j * B + k * M := by
  intro d
  let g : ℤ := Int.gcd A B
  have hg : d ∣ g := Int.gcd_dvd_left _ _
  refine ⟨hg.trans (Int.gcd_dvd_left _ _), hg.trans (Int.gcd_dvd_right _ _),
    Int.gcd_dvd_right _ _, g.gcdA M * A.gcdA B, g.gcdA M * A.gcdB B, g.gcdB M, ?_⟩
  have he : d = g * g.gcdA M + M * g.gcdB M := Int.gcd_eq_gcd_ab _ _
  have hu : g = A * A.gcdA B + B * A.gcdB B := Int.gcd_eq_gcd_ab _ _
  linear_combination he + g.gcdA M * hu

/-- 任意端点的充要条件。模数允许为负数，端点可以为零。 -/
theorem wedge_iff_content (hM : M ≠ 0) :
    let d := wedgeContent A B M
    (d ∣ C ∧ d ∣ D ∧ M * d ∣ A * D - B * C) ↔
      ∀ u v : ℤ, M ∣ u * A + v * B → M ∣ u * C + v * D := by
  intro d
  obtain ⟨ha,hb,hm,i,j,k,he⟩ := wedgeContent_spec A B M
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hM hm
  constructor
  · rintro ⟨hC,hD,hw⟩
    exact wedge_of_proportional (proportional_of_wedge_aux hd he hC hD hw)
  · intro ht
    obtain ⟨a,ha⟩ : d ∣ A := ha
    obtain ⟨b,hb⟩ : d ∣ B := hb
    obtain ⟨m,hm⟩ : d ∣ M := hm
    have hr : m ≠ 0 := right_ne_zero_of_mul (hm ▸ hM : d * m ≠ 0)
    have h₁ := ht m 0 ⟨a, by rw [hm,ha]; ring⟩
    have h₂ := ht 0 m ⟨b, by rw [hm,hb]; ring⟩
    have h₃ := ht (-b) a ⟨0, by rw [ha,hb]; ring⟩
    rw [zero_mul, add_zero, hm, mul_comm d m] at h₁
    rw [zero_mul, zero_add, hm, mul_comm d m] at h₂
    refine ⟨(mul_dvd_mul_iff_left hr).mp h₁, (mul_dvd_mul_iff_left hr).mp h₂, ?_⟩
    rw [ha,hb,show d * a * D - d * b * C = d * (-b * C + a * D) by ring, mul_comm M]
    exact mul_dvd_mul_left _ h₃

/-- 同一个比例同时实现两个坐标，不必逐个线性形式选取比例。 -/
theorem wedge_iff_proportional (hM : M ≠ 0) :
    (∀ u v : ℤ, M ∣ u * A + v * B → M ∣ u * C + v * D) ↔
      ∃ t : ℤ, M ∣ C - t * A ∧ M ∣ D - t * B := by
  refine ⟨fun ht ↦ ?_,wedge_of_proportional⟩
  obtain ⟨_,_,hm,i,j,k,he⟩ := wedgeContent_spec A B M
  obtain ⟨hC,hD,hw⟩ := (wedge_iff_content hM).mpr ht
  exact proportional_of_wedge_aux (ne_zero_of_dvd_ne_zero hM hm) he hC hD hw

/-- 真根在第一端点给出精确零等式。对非本原系数向量保留其内容。 -/
theorem wedge_at_root (h : u * A + v * B = 0) :
    (Int.gcd u v : ℤ) * (A * D - B * C) =
      (A * u.gcdB v - B * u.gcdA v) * (u * C + v * D) := by
  rw [Int.gcd_eq_gcd_ab]
  linear_combination (u.gcdA v * D - u.gcdB v * C) * h

/-- 系数向量本原时，行列式等于另一端点的线性形式乘以一个显式整数。 -/
theorem wedge_at_primitive_root (hu : u.natAbs.gcd v.natAbs = 1) (h : u * A + v * B = 0) :
    A * D - B * C = (A * u.gcdB v - B * u.gcdA v) * (u * C + v * D) := by
  have hw := wedge_at_root (C := C) (D := D) h
  rwa [Int.gcd_eq_natAbs, hu, Int.natCast_one, one_mul] at hw

/-- 对调端点与系数向量，另一个整除方向也成立。 -/
private theorem wedge_root_dvd (h : u * A + v * B = 0) :
    (Int.gcd A B : ℤ) * (u * C + v * D) ∣ (Int.gcd u v : ℤ) * (A * D - B * C) := by
  rw [wedge_at_root h]
  exact mul_dvd_mul_right (dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)) _

/-- 消除符号后，比例的绝对值完全由两向量的内容确定。零向量也允许。 -/
theorem wedge_root_exact (h : u * A + v * B = 0) :
    Int.gcd u v * (A * D - B * C).natAbs = Int.gcd A B * (u * C + v * D).natAbs := by
  have h₁ := wedge_root_dvd (C := C) (D := D) h
  have h' : A * u + B * v = 0 := by rwa [mul_comm A, mul_comm B]
  have h₂ := wedge_root_dvd (C := D) (D := -C) h'
  rw [show A * D + B * -C = A * D - B * C by ring,
    show u * -C - v * D = -(u * C + v * D) by ring, mul_neg, dvd_neg] at h₂
  have he := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h₂) (Int.natAbs_dvd_natAbs.mpr h₁)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using he

/-- 非本原时也可处理零模数。第一端点为零向量时须保留第二端点为零的条件。 -/
theorem wedge_zero_iff :
    (A * D - B * C = 0 ∧ (A = 0 → B = 0 → C = 0 ∧ D = 0)) ↔
      ∀ u v : ℤ, u * A + v * B = 0 → u * C + v * D = 0 := by
  constructor
  · rintro ⟨hw,hz⟩ u v h
    by_cases ha : A = 0
    · by_cases hb : B = 0
      · rw [(hz ha hb).1,(hz ha hb).2,mul_zero,mul_zero,add_zero]
      apply mul_left_cancel₀ hb
      linear_combination D * h - u * hw
    apply mul_left_cancel₀ ha
    linear_combination C * h + v * hw
  · intro h
    have hw := h (-B) A (by ring)
    rw [neg_mul,add_comm,← sub_eq_add_neg] at hw
    refine ⟨hw, fun ha hb ↦ ⟨?_,?_⟩⟩
    · simpa only [one_mul,zero_mul,add_zero] using h 1 0 (by simp [ha])
    · simpa only [one_mul,zero_mul,zero_add] using h 0 1 (by simp [hb])

end Erdos677.Ray
