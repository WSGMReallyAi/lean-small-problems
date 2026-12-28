module

public import LeanSmallProblems.Erdos677.JointUnit

/-!
# 一阶格点条件的精确化

在一个指定的最高幂位置写 X = m + i，余下因子写为 X + (r - i)。
若模数整除 X 乘增量及增量的平方，任意移动的差只剩固定的线性项。
-/

@[expose] public section
namespace Erdos677.JointLinear
open Finset
variable {ι κ : Type*} {x y h g Q : ℤ}

def side (I : Finset ι) (r : ι → ℤ) (x : ℤ) : ℤ := x * ∏ i ∈ I, (x + r i)

theorem variation (I : Finset ι) (r : ι → ℤ) (x h : ℤ) :
    ∃ a : ℤ, (∏ i ∈ I, (x + h + r i)) = (∏ i ∈ I, (x + r i)) + h * a := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨(∏ j ∈ I, (x + r j)) + (x + h + r i) * a, ?_⟩
    rw [prod_insert hi, prod_insert hi, ha]
    ring

theorem step (I : Finset ι) (r : ι → ℤ)
    (h₁ : Q ∣ x * h) (h₂ : Q ∣ h ^ 2) :
    side I r (x + h) - side I r x ≡ (∏ i ∈ I, r i) * h [ZMOD Q] := by
  obtain ⟨a, ha⟩ := variation I r x h
  obtain ⟨b, hb⟩ := variation I r 0 x
  simp only [zero_add] at hb
  rw [Int.modEq_iff_dvd, side, side, ha, hb]
  convert dvd_add (dvd_mul_of_dvd_left h₁ (-(a + b))) (dvd_mul_of_dvd_left h₂ (-a)) using 1
  ring

theorem linear (I : Finset ι) (r : ι → ℤ) (hx : Q ∣ x ^ 2) :
    side I r x ≡ (∏ i ∈ I, r i) * x [ZMOD Q] := by
  simpa [side] using step I r (x := 0) (by simp) hx

theorem test (I : Finset ι) (J : Finset κ) (r : ι → ℤ) (s : κ → ℤ) (A B : ℤ)
    (hx : Q ∣ x ^ 2) (hy : Q ∣ y ^ 2) :
    Q ∣ A * side I r x - B * side J s y ↔
    Q ∣ A * ((∏ i ∈ I, r i) * x) - B * ((∏ j ∈ J, s j) * y) :=
  (((linear I r hx).mul_left A).sub ((linear J s hy).mul_left B)).dvd_iff

theorem move (I : Finset ι) (J : Finset κ) (r : ι → ℤ) (s : κ → ℤ) (A B : ℤ)
    (hx : Q ∣ x * h) (hy : Q ∣ y * g) (hh : Q ∣ h ^ 2) (hg : Q ∣ g ^ 2)
    (hb : Q ∣ A * side I r x - B * side J s y) :
    Q ∣ A * side I r (x + h) - B * side J s (y + g) ↔
    Q ∣ A * ((∏ i ∈ I, r i) * h) - B * ((∏ j ∈ J, s j) * g) := by
  have he := (((step I r hx hh).mul_left A).sub ((step J s hy hg).mul_left B)).dvd_iff
  rw [← he]
  rw [show A * (side I r (x + h) - side I r x) - B * (side J s (y + g) - side J s y) =
      (A * side I r (x + h) - B * side J s (y + g)) - (A * side I r x - B * side J s y)
        by ring]
  exact ⟨fun h ↦ dvd_sub h hb, fun h ↦ by simpa using dvd_add h hb⟩

end Erdos677.JointLinear
