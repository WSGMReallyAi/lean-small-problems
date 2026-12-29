module

public import LeanSmallProblems.Erdos677.JetContent
public import LeanSmallProblems.Erdos677.PeakFamily

/-!
# 一格的任意阶归一化与尖锐的图像证书

T 是分支截断在 u 的值，y 是同一处的真实分支值，v 是大点的另一坐标。
通过大点的式 A(Y-T(X)) - B X^d 在分支上的归一化读数可以达到精确的最小赋值。
-/

@[expose] public section
namespace Erdos677.JetGraph

variable {R : Type*} [CommRing R] [IsDomain R] {p u v y t z w : R} {e s d n : ℕ}

/-- 消失阶至多 d 时，从横向精度中最多扣除 d 次参数。 -/
theorem lower (hp : p ≠ 0) (hu : u = p ^ e * z) (hz : IsUnit z)
    (h : e * d + n ≤ s) {r : ℕ} (hr : r ≤ d) {x : R}
    (hx : p ^ s ∣ u ^ r * x) : p ^ n ∣ x := by
  exact JetContent.cancel (μ := 0) hp hu hz (by simpa using hx)
    (by have := Nat.mul_le_mul_left e hr; omega : 0 + e * r + n ≤ s)

lemma drop (e d s : ℕ) : e * d + (s - e * d) = s + (e * d - s) := by omega

/-- 截断误差 y-t 多含一次 u。构造 A、B，并同时控制二者的公共因子。
若 B = 0，可以加上 X^d (X-u)，不改变两点的取值。 -/
theorem sharp (hp : p ≠ 0) (hu : u = p ^ e * z) (hz : IsUnit z)
    (hw : IsUnit w) (hδ : y - v = p ^ s * w) (ht : u ^ (d + 1) ∣ y - t) :
    ∃ A B C : R, A * (v - t) = B * u ^ d ∧
      A * (y - t) - B * u ^ d = u ^ d * (p ^ (s - e * d) * w) ∧
      (∀ a : R, a ∣ A → a ∣ B → IsUnit a) ∧ B + C * u ≠ 0 := by
  obtain ⟨a,ha⟩ := ht
  let A := p ^ (e * d - s) * z ^ d
  let B := A * u * a - p ^ (s - e * d) * w
  have hu' : u ^ d = p ^ (e * d) * z ^ d := by rw [hu,mul_pow,pow_mul]
  have hm : A * (p ^ s * w) = u ^ d * (p ^ (s - e * d) * w) := by
    rw [hu']
    have he : p ^ s * p ^ (e * d - s) = p ^ (e * d) * p ^ (s - e * d) := by
      rw [← pow_add,← pow_add,drop]
    unfold A
    linear_combination (z ^ d * w) * he
  have hy : A * (y - t) - B * u ^ d = u ^ d * (p ^ (s - e * d) * w) := by
    rw [ha,pow_succ]
    unfold B
    ring
  obtain ⟨C,hC⟩ : ∃ C : R, B + C * u ≠ 0 := by
    by_cases hB : B = 0
    · refine ⟨1,?_⟩
      simpa only [hB,one_mul,zero_add,hu] using mul_ne_zero (pow_ne_zero e hp) hz.ne_zero
    · exact ⟨0,by simpa⟩
  refine ⟨A,B,C,?_,hy,?_,hC⟩
  · rw [← hm,← hδ] at hy
    linear_combination hy
  intro b hb hc
  rcases le_total (e * d) s with hl | hl
  · have hA : IsUnit A := by
      simpa only [A,Nat.sub_eq_zero_of_le hl,pow_zero,one_mul] using (hz.pow d)
    exact isUnit_iff_dvd_one.mpr (hb.trans hA.dvd)
  have hw' : b ∣ A * u * a - B := dvd_sub ((hb.mul_right u).mul_right a) hc
  have hd : b ∣ w := by
    simpa only [B,sub_sub_cancel,Nat.sub_eq_zero_of_le hl,pow_zero,one_mul] using hw'
  exact isUnit_iff_dvd_one.mpr (hd.trans hw.dvd)

/-- 读数取到上式给出的值，故通过正精度 n 的门槛也是必要的。 -/
theorem threshold (hp : p ≠ 0) (hn : ¬ IsUnit p) (hw : IsUnit w) (h : 0 < n) :
    p ^ n ∣ p ^ (s - e * d) * w ↔ e * d + n ≤ s := by
  rw [hw.dvd_mul_right,pow_dvd_pow_iff hp hn]
  omega

/-- 曲线横向误差在除去公共幂后的指数为 b。换算回全表的旧阶数。 -/
theorem shift {b h : ℕ} (hh : 0 < h) :
    e * d + e * h ≤ e + b ↔ (d + h - 1) * e ≤ b := by
  have ht : (d + h - 1) * e + e = e * d + e * h := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d + h)]
    ring
  omega

open Packets PeakFamily Alignment.Sieve PeakUnit Finset

/-- 真正的算术接口。允许格子独立规定最高阶与所取精度。 -/
theorem combine (m n k : ℕ) (D H : ℕ × ℕ → ℕ) :
    (∀ z ∈ grid k, packet m n k z ^ (D z + H z - 1) ∣ defect m n k) ↔
    common m n k * ∏ z ∈ grid k, packet m n k z ^ (D z + H z - 1) ∣
      Nat.dist (lcmInterval m k) (lcmInterval n k) := by
  let f := fun z => D z + H z - 1
  let t := fun z => packet m n k z ^ f z
  have hd : ∀ z ∈ grid k, t z ∣ packet m n k z ^ f z := fun _ _ => dvd_rfl
  rw [← PeakFamily.exact (e := f) (t := t) (m := m) (n := n) (Subset.refl _) hd]
  unfold passes
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  exact (PeakJet.digit_iff hi hj (hd _ hz)).symm

end Erdos677.JetGraph
