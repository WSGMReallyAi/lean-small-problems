module

public import LeanSmallProblems.Erdos677.RayTailScale
public import LeanSmallProblems.Erdos677.RayZeroScale
public import LeanSmallProblems.Erdos677.RayBandHeight

/-!
# 真实碰撞的两条恢复路径必须相容

在固定方向上，从乘积读出的尺度必须通过零侧的长度整除或单位侧的单素数提升。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k m n p q g D : ℕ}

/-- 系数恒等式对每个可用 D 都自动成立。 -/
theorem collision_linearTail (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let S := jointMod k A B p q D
    let R := jointRoot k A B p q D
    let F := scaledPoly k A B p q G
    linearTail F S R := by
  have hp := Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega)
  exact scaled_linearTail (by omega) hp.le (budget_power_gap hk hm he hx hy (by omega)) hd

/-- 全高度下的必要条件，精度由静态平方上界决定。 -/
theorem collision_length_or_prime {j : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let U := squareCeiling k A B p q
    let S := jointMod k A B p q D
    let R := jointRoot k A B p q D
    let F := scaledPoly k A B p q G
    U < 2 ^ (2 ^ j) →
    ((g * D) ^ 2 ∣ offsetLcm k ^ 2 * offsetMoment k ∧
      reducedScale g k ^ 4 ∣ strippedDiff k A B p q) ∨
      ∃ l ∈ S.primeFactors, ¬ (l : ℤ) ∣ R ∧ (↑((G / g) ^ 2 : ℕ) : ℤ) = liftRead F ⟨l,R⟩ j := by
  intro A B G U S R F hj
  exact length_or_prime hk hm he hx hy hd hj (collision_linearTail hk hm he hx hy hd)

/-- 两种读数不相容就排除碰撞。无需假设 S > U，也无需逐一验证原方程的整数根。 -/
theorem read_lift_reject {j : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : p.Coprime q) (hh : k ^ 2 ≤ 3 * m)
    (hd : usable k (coef n m k) (coef m n k) p q D) :
    let A := coef n m k
    let B := coef m n k
    let a := readScale p q k (first p q k A B)
    let G := spanCap k A B p q
    let U := squareCeiling k A B p q
    let S := jointMod k A B p q D
    let R := jointRoot k A B p q D
    let F := scaledPoly k A B p q G
    U < 2 ^ (2 ^ j) →
    (¬ ((a * D) ^ 2 ∣ offsetLcm k ^ 2 * offsetMoment k ∧
      reducedScale a k ^ 4 ∣ strippedDiff k A B p q)) →
    (∀ l ∈ S.primeFactors, ¬ (l : ℤ) ∣ R →
      (↑((G / a) ^ 2 : ℕ) : ℤ) ≠ liftRead F ⟨l,R⟩ j) →
    lcmInterval m k ≠ lcmInterval n k := by
  intro A B a G U S R F hj hz hu he
  have ha : a = g := scale_read_of_height hk hm hx hy hp hh he
  rw [ha] at hz hu
  obtain ⟨l,hl,hr,hlift⟩ := (collision_length_or_prime hk hm he hx hy hd hj).resolve_left hz
  exact hu l hl hr hlift

end Erdos677.Ray
