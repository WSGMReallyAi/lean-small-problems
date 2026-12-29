module

public import LeanSmallProblems.Erdos677.JetRow

/-!
# 全部系数约去共同幂后的精度

一组首项读数在某个方阵上可逆时，行列式给出对所有本原输入同时有效的
公共因子上限。一个足够高精度的误差可抵消这项损失和交数损失。
-/

@[expose] public section
namespace Erdos677.JetContent
open Matrix Finset

variable {R ι : Type*} [CommRing R] [IsDomain R] {p : R}
  {r μ e h c s : ℕ} {u v w : R}

omit [IsDomain R] in
/-- 输入向量有一个单位坐标。不要求变换在剩余域可逆。 -/
theorem minor [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (x : ι → R)
    (hx : ∃ i, IsUnit (x i)) (hd : ∀ i, p ^ μ ∣ (A *ᵥ x) i) : p ^ μ ∣ A.det := by
  obtain ⟨i,hi⟩ := hx
  have hh : p ^ μ ∣ (A.adjugate *ᵥ A *ᵥ x) i := by
    apply Finset.dvd_sum
    exact fun j _ => dvd_mul_of_dvd_right (hd j) _
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at hh
  exact hi.dvd_mul_right.mp hh

theorem bound [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (x : ι → R)
    (hp : p ≠ 0) (hn : ¬IsUnit p)
    (hx : ∃ i, IsUnit (x i)) (hd : ∀ i, p ^ μ ∣ (A *ᵥ x) i)
    (ha : A.det = p ^ c * w) (hw : IsUnit w) : μ ≤ c := by
  have h := minor A x hx hd
  rw [ha,hw.dvd_mul_right] at h
  exact (pow_dvd_pow_iff hp hn).mp h

/-- u 是横向局部参数，v 是除去公共幂与接触阶后的读数。 -/
theorem cancel (hp : p ≠ 0) (hu : u = p ^ e * w) (hw : IsUnit w)
    (hd : p ^ s ∣ p ^ μ * u ^ r * v) (hs : μ + e * r + h ≤ s) : p ^ h ∣ v := by
  have ht := (pow_dvd_pow p hs).trans hd
  rw [hu,mul_pow,← pow_mul,← mul_assoc,← pow_add,pow_add _ (_ + _) h,
    mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hp),(hw.pow r).dvd_mul_left] at ht
  exact ht

/-- 给定行列式与次数上界后，一份误差同时控制全部本原式。 -/
theorem uniform [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) {D : ℕ}
    (hp : p ≠ 0) (hn : ¬IsUnit p) (hd : A.det = p ^ c * w) (hw : IsUnit w)
    (hs : c + e * D + h ≤ s) (x : ι → R) (hx : ∃ i, IsUnit (x i))
    (hm : ∀ i, p ^ μ ∣ (A *ᵥ x) i)
    (hr : r ≤ D) {a : R} (hu : u = p ^ e * a) (ha : IsUnit a)
    (he : p ^ s ∣ p ^ μ * u ^ r * v) : p ^ h ∣ v := by
  have := bound A x hp hn hx hm hd hw
  have := Nat.mul_le_mul_left e hr
  exact cancel hp hu ha he (by omega)

omit [IsDomain R] in
/-- 两个点的第二坐标足够接近时，过第一个点的任意整多项式都在第二点近似为零。 -/
theorem transport (F : Polynomial R) (h₁ : F.eval u = 0)
    (hd : p ^ s ∣ v - u) : p ^ s ∣ F.eval v := by
  simpa only [h₁, sub_zero] using hd.trans (Polynomial.sub_dvd_eval_sub v u F)

end Erdos677.JetContent
