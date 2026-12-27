module

public import LeanSmallProblems.Erdos677.RaySecant

/-!
# 有限精度唯一性的边界

此处只给出放宽模型的反例。两点可为任意互素的正整数（特别是相邻整数的平方）。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial

/-- 两点都是精确根，因而通过所有精度的检验。 -/
theorem split_sharp {x y : ℕ} (hc : x.Coprime y) :
    let S := x * y
    let R := (x : ℤ) + (y : ℤ)
    let F : ℤ[X] := (X - C (x : ℤ)) * (X - C (y : ℤ))
    linearTail F S R ∧ rootSplit S R x x y ∧ rootSplit S R y y x ∧
      F.eval (x : ℤ) = 0 ∧ F.eval (y : ℤ) = 0 := by
  intro S R F
  refine ⟨⟨1,1,1,by simp,?_⟩,⟨rfl,hc,dvd_refl _,?_,hc.symm⟩,
    ⟨mul_comm _ _,hc.symm,dvd_refl _,?_,hc⟩,by simp [F],by simp [F]⟩
  · simp only [F,S,R,Nat.cast_mul,map_mul,map_add,map_one,pow_one]
    ring
  · simp [R]
  · rw [show R = (y : ℤ) + x from add_comm _ _]
    simp

/-- 对任意 N，两个不同平方候选允许 S/U² > N/(N+1)。 -/
theorem split_square_sharp (N : ℕ) :
    ∃ u v S : ℕ, ∃ R : ℤ, ∃ F : ℤ[X],
      0 < u ∧ u < v ∧ S = u ^ 2 * v ^ 2 ∧ N * (v ^ 2) ^ 2 < (N + 1) * S ∧
      linearTail F S R ∧ rootSplit S R (u ^ 2) (u ^ 2) (v ^ 2) ∧
      rootSplit S R (v ^ 2) (v ^ 2) (u ^ 2) ∧
      F.eval (↑(u ^ 2 : ℕ) : ℤ) = 0 ∧ F.eval (↑(v ^ 2 : ℕ) : ℤ) = 0 := by
  let u := 2 * N + 1
  let v := u + 1
  have hc : u.Coprime v := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have he := split_sharp ((hc.pow_left 2).pow_right 2)
  refine ⟨u,v,u ^ 2 * v ^ 2,_,_,by unfold u; omega,by unfold v; omega,rfl,?_,he⟩
  have hh : N * v ^ 2 < (N + 1) * u ^ 2 := by
    unfold v u
    nlinarith
  rw [sq (v ^ 2), ← mul_assoc, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hh (pow_pos (Nat.succ_pos _) 2)

end Erdos677.Ray
