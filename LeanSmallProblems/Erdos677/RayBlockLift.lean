module

public import LeanSmallProblems.Erdos677.RayTailCollision
public import LeanSmallProblems.Erdos677.RayLengthBlock

/-!
# 由长度和读出的尺度直接指定全部可逆提升

零分支约分留下的分母恰是单位侧的完整模数。任意约数（含合数）都必须
以无精度损失的提升恢复同一平方。一个约数失败即可排除碰撞。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Polynomial

variable {k p q g D m n x a b S M j : ℕ} {F : ℤ[X]} {R : ℤ}

/-- 可用任意子模数，并保留它的完整幂次。 -/
theorem rootSplit.every_lift (h : rootSplit S R x a b) (ht : linearTail F S R)
    (hf : F.eval (x : ℤ) = 0) (hM : 0 < M) (hd : M ∣ b) :
    M.Coprime R.natAbs ∧ liftDivisor F R M = 1 ∧
    ∀ j : ℕ, x < M ^ (2 ^ j) → (x : ℤ) = liftRead F ⟨M,R⟩ j := by
  have hr := h.coprime_root.of_dvd_left hd
  have hu : M.Coprime (F.derivative.eval R).natAbs := by
    apply Nat.coprime_of_dvd
    intro l hl hlm hlf
    have hs := hlm.trans (hd.trans ((dvd_mul_left _ _).trans h.1.dvd))
    apply ht.simple hl hs _ (Int.natCast_dvd.mpr hlf)
    exact fun h₁ ↦ hl.not_dvd_one ((Nat.dvd_gcd hlm
      (Int.natCast_dvd.mp h₁)).trans hr.gcd_eq_one.dvd)
  have he : liftDivisor F R M = 1 := hu.symm.gcd_eq_one
  refine ⟨hr,he,fun j hj ↦ ?_⟩
  apply root_lift_decode hM ((Int.natCast_dvd_natCast.mpr hd).trans h.2.2.2.1) hf j
    (Int.natCast_nonneg _)
  apply Int.ofNat_lt.mpr
  simpa only [liftPower,he, Nat.div_one, one_mul] using hj

/-- 真实碰撞在任意可用 D 上的精确分母和全部提升。不需要高度界。 -/
theorem collision_every_lift (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let F := scaledPoly k A B p q G
    let x := (G / g) ^ 2
    let S := jointMod k A B p q D
    let R := jointRoot k A B p q D
    let b := lengthBlock k g D
    rootSplit S R x (S.gcd x) b ∧
    ∀ M : ℕ, 0 < M → M ∣ b → M.Coprime R.natAbs ∧ liftDivisor F R M = 1 ∧
      ∀ j : ℕ, x < M ^ (2 ^ j) → (x : ℤ) = liftRead F ⟨M,R⟩ j := by
  intro A B G F x S R b
  obtain ⟨t,ht,hgt,_,hf,hh⟩ := joint_recovery (fun _ : Empty ↦ 0) hk hm he hx hy
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hxt : x = t ^ 2 := by
    have ht' : G / g = t := Nat.div_eq_of_eq_mul_left hg (hgt.symm.trans (mul_comm _ _))
    rw [show x = (G / g) ^ 2 from rfl, ht']
  have hs : rootSplit S R (t ^ 2) (S.gcd (t ^ 2)) b := by
    unfold b
    rw [← joint_block_eq hk hm he hx hy hd ht hgt]
    exact (hh D hd).1
  rw [hxt]
  exact ⟨hs,fun _ hM hd' ↦ hs.every_lift (collision_linearTail hk hm he hx hy hd) hf hM hd'⟩

/-- 只比较一个由长度和双侧读数指定的约数，含合数。 -/
theorem read_block_reject (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : p.Coprime q) (hh : k ^ 2 ≤ 3 * m)
    (hd : usable k (coef n m k) (coef m n k) p q D) (hM : 0 < M) :
    let A := coef n m k
    let B := coef m n k
    let a := readScale p q k (first p q k A B)
    let G := spanCap k A B p q
    let x := (G / a) ^ 2
    let R := jointRoot k A B p q D
    let F := scaledPoly k A B p q G
    M ∣ lengthBlock k a D → x < M ^ (2 ^ j) → (x : ℤ) ≠ liftRead F ⟨M,R⟩ j →
      lcmInterval m k ≠ lcmInterval n k := by
  intro A B a G x R F hdiv hj hne he
  have ha : a = g := scale_read_of_height hk hm hx hy hp hh he
  unfold x at hj hne
  rw [ha] at hdiv hj hne
  exact hne (((collision_every_lift hk hm he hx hy hd).2 M hM hdiv).2.2 j hj)

end Erdos677.Ray
