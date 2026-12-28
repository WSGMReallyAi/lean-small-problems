module

public import LeanSmallProblems.Erdos677.JointSieve

/-!
# 在指定的最高幂位置任意提升

每个未标记偏移归一化后都有形如 1 + p c x 的因子。
在有限交换环中只需 p 幂零，因子个数、重复次数和系数均任意。
-/

@[expose] public section
namespace Erdos677.JointUnit
open Finset
variable {ι R : Type*} [CommRing R]

def localMap (S : Finset ι) (p : R) (c : ι → R) (x : R) :=
  x * ∏ i ∈ S, (1 + p * c i * x)

theorem difference (S : Finset ι) (p : R) (c : ι → R) (x y : R) :
    ∃ t : R, localMap S p c x - localMap S p c y = (x - y) * (1 + p * t) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [localMap]⟩
  | @insert i S hi ih =>
    obtain ⟨t,ht⟩ := ih
    have he (z : R) : localMap (insert i S) p c z = localMap S p c z * (1 + p * c i * z) := by
      rw [localMap, localMap, prod_insert hi]
      ring
    refine ⟨t + c i * x + p * t * c i * x + localMap S p c y * c i,?_⟩
    rw [he,he]
    linear_combination (1 + p * c i * x) * ht

theorem inject (S : Finset ι) {p : R} (hp : IsNilpotent p) (c : ι → R) :
    Function.Injective (localMap S p c) := by
  intro x y he
  obtain ⟨t,ht⟩ := difference S p c x y
  have hn : IsNilpotent (p * t) := by
    obtain ⟨d,hd⟩ := hp
    exact ⟨d,by rw [mul_pow, hd, zero_mul]⟩
  have hu : IsUnit (1 + p * t) := hn.isUnit_one_add
  apply sub_eq_zero.mp
  apply hu.mul_left_inj.mp
  rw [← ht, he, sub_self, zero_mul]

/-- 归一化最高层在每个精度上恰有一个单位解。 -/
theorem solve [Finite R] (S : Finset ι) {p : R} (hp : IsNilpotent p) (c : ι → R)
    {b : R} (hb : IsUnit b) : ∃! x : R, IsUnit x ∧ localMap S p c x = b := by
  have hi := inject S hp c
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi b
  have hu : IsUnit (localMap S p c x) := hx.symm ▸ hb
  exact ⟨x, ⟨isUnit_of_mul_isUnit_left hu,hx⟩, fun _ hy ↦ hi (hy.2.trans hx.symm)⟩

theorem lift {p h : ℕ} [NeZero (p ^ h)] (S : Finset ι) (c : ι → ZMod (p ^ h))
    {b : ZMod (p ^ h)} (hb : IsUnit b) :
    ∃! x : ZMod (p ^ h), IsUnit x ∧ localMap S (p : ZMod (p ^ h)) c x = b := by
  apply solve S _ c hb
  exact ⟨h,by rw [← Nat.cast_pow, ZMod.natCast_self]⟩

end Erdos677.JointUnit
