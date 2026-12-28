module

public import LeanSmallProblems.Erdos677.AnchorPair

/-!
# 未用完的交数和剩余消元因子

按投影重数给出整除时，剩余次数只需按交数缺口估计。
对不同格点只计一次的版本，直接从两条曲线的零点推出。
-/

@[expose] public section
namespace Erdos677.AnchorDefect
open Polynomial Finset Packets AnchorContent AnchorProjection AnchorDivision AnchorShear AnchorPair
open scoped Polynomial.Bivariate
variable {P Q : ℤ[X][Y]} {a b k d t e : ℕ} {S : Finset (ℕ × ℕ)}
  {r : ℕ × ℕ → ℕ}

theorem remaining (hp : bound a P) (hq : bound b Q) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : elim P Q a b ≠ 0) (hr : ∀ z ∈ S, part z ^ r z ∣ elim P Q a b) :
    ∃ E : ℤ[X][Y], E ≠ 0 ∧ E.natDegree + (∑ z ∈ S, r z) ≤ a * b ∧
      ∀ m n : ℕ, (P.evalEval (m : ℤ) (n : ℤ)).natAbs.gcd (Q.evalEval (m : ℤ) (n : ℤ)).natAbs ∣
        size (E.eval (line m n)) * ∏ z ∈ S, cell m n z ^ r z := by
  obtain ⟨E,he,hn,hd⟩ := residual hr hne
  refine ⟨E,hn,hd.le.trans (AnchorResultant.degree (total hp) (total hq)),?_⟩
  intro m n
  obtain ⟨A,B,h⟩ := at_point hp hq hab m n
  rw [he,eval_mul,specialize] at h
  exact upper h

theorem different (hp : bound a P) (hq : bound b Q) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : elim P Q a b ≠ 0) (hpz : ∀ z ∈ S, hits P z) (hqz : ∀ z ∈ S, hits Q z) :
    ∃ E : ℤ[X][Y], E ≠ 0 ∧ E.natDegree + S.card ≤ a * b ∧
      ∀ m n : ℕ, (P.evalEval (m : ℤ) (n : ℤ)).natAbs.gcd (Q.evalEval (m : ℤ) (n : ℤ)).natAbs ∣
        size (E.eval (line m n)) * ∏ z ∈ S, cell m n z := by
  have hr : ∀ z ∈ S, part z ^ 1 ∣ elim P Q a b := fun z hz ↦
    by rw [pow_one]; exact root_factor hp hq hab (hpz z hz) (hqz z hz)
  simpa using remaining (r := fun _ ↦ 1) hp hq hab hne hr

theorem loss_identity (he : 0 < e) (hd : e ≤ d) (hk : d < k) :
    e * e + (d - e) * k + (k - 1) + (e - 1) * (k - (e + 1)) = d * k := by
  zify [show e + 1 ≤ k by omega,hd,show 1 ≤ k by omega,he]
  ring

/-- 过候选的一个 e 次分量消耗至多 e²，其余部分只用普通交数界。 -/
theorem component (he : 0 < e) (hd : e ≤ d) (hk : d < k)
    (ht : t ≤ e * e + (d - e) * k) : t + (k - 1) ≤ d * k := by
  have hh := loss_identity he hd hk
  omega

theorem equality (he : 0 < e) (hd : e ≤ d) (hk : d < k)
    (ht : t ≤ e * e + (d - e) * k) (heq : t + (k - 1) = d * k) :
    e = 1 ∨ e + 1 = k := by
  by_contra! h
  have he' : 0 < (e - 1) * (k - (e + 1)) := Nat.mul_pos (by omega) (by omega)
  have hh := loss_identity he hd hk
  omega

end Erdos677.AnchorDefect
