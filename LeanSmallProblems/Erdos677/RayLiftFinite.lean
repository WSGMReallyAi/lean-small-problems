module

public import LeanSmallProblems.Erdos677.RayRecover

/-!
# 有限精度提升的充要条件

导数在初始模数下可逆时，第 j 次读数只检验初始同余和模 M^(2^j) 的多项式方程。
精度超过候选高度可以读出唯一代表元，仍须另行检验整数方程。
-/

@[expose] public section
namespace Erdos677.Ray

/-- 对任意整数，有限精度下满足两个同余恰好等价于落在提升后的剩余类中。 -/
theorem liftIter_iff_finite {M : ℕ} {F : Polynomial ℤ} {R : ℤ} (hm : 0 < M)
    (hd : liftDivisor F R M = 1) (hr : (M : ℤ) ∣ F.eval R) (j : ℕ) (z : ℤ) :
    (↑(M ^ (2 ^ j) : ℕ) : ℤ) ∣ z - liftIter F R M j ↔
      (M : ℤ) ∣ z - R ∧ (↑(M ^ (2 ^ j) : ℕ) : ℤ) ∣ F.eval z := by
  induction j generalizing z with
  | zero =>
    rw [pow_zero, pow_one, liftIter]
    refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
    exact (dvd_sub_left hr).mp (h.trans (Polynomial.sub_dvd_eval_sub z R F))
  | succ j ih =>
    obtain ⟨hR,hF⟩ := (ih (liftIter F R M j)).mp (by rw [sub_self]; exact dvd_zero _)
    have hc : (F.derivative.eval (liftIter F R M j)).natAbs.Coprime M :=
      (liftDivisor_congr F hR).trans hd
    have hd' : liftDivisor F (liftIter F R M j) (M ^ (2 ^ j)) = 1 :=
      (hc.pow_right _).gcd_eq_one
    have hh : (↑(M ^ (2 ^ j) : ℕ) : ℤ) * liftDivisor F (liftIter F R M j) (M ^ (2 ^ j)) ∣
        F.eval (liftIter F R M j) := by
      rwa [hd', Nat.cast_one, mul_one]
    have hs := liftResidue_class (x := z) (pow_pos hm _) hh
    rw [liftModulus, hd', Nat.div_one, ← sq, ← Nat.cast_pow] at hs
    have hp : liftPower F R M j = M ^ (2 ^ j) := by simp [liftPower, hd]
    rw [liftIter, hp, pow_succ 2 j, pow_mul, ← hs, ih]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦
      ⟨⟨h.1,(Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (by decide : 2 ≠ 0))).trans h.2⟩,h.2⟩⟩

/-- 在一个完整代表区间中，有限精度的读数恰好给出上述同余的唯一解。 -/
theorem liftRead_iff_finite {M x : ℕ} {F : Polynomial ℤ} {R : ℤ} (hm : 0 < M)
    (hd : liftDivisor F R M = 1) (hr : (M : ℤ) ∣ F.eval R) (j : ℕ)
    (hx : x < M ^ (2 ^ j)) :
    (x : ℤ) = liftRead F ⟨M,R⟩ j ↔
      (M : ℤ) ∣ (x : ℤ) - R ∧ (↑(M ^ (2 ^ j) : ℕ) : ℤ) ∣ F.eval (x : ℤ) := by
  rw [← liftIter_iff_finite hm hd hr j, ← Int.modEq_iff_dvd]
  simp only [liftRead, liftPower, hd, Nat.div_one, one_mul, Int.ModEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg x) (Int.ofNat_lt.mpr hx), eq_comm]

end Erdos677.Ray
