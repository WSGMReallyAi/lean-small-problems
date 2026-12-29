module

public import LeanSmallProblems.Erdos677.RelayGrowth
public import LeanSmallProblems.Erdos677.ShiftShadow

/-!
# 平移表与共同整数的同时保持

同一个新起点保持所有偏移上的损耗、最小公倍数的指定同余、
共同整数和外侧终点，同时把增长位置压到损耗直接保证的最小集合。
-/

@[expose] public section
namespace Erdos677.RelayLift
open Period RelayGrowth RelayRange RelayDepth RelayFlank RelayRound
open scoped Nat

variable {a x y k d Q : ℕ}

def modulus (k d Q : ℕ) := Nat.lcmUpto (k - 1) * (k ! * (cross k d * Q))

theorem loss_equal (h : x ≡ y [MOD modulus k d Q]) : loss x k = loss y k :=
  periodic (h.of_dvd (dvd_mul_right _ _))

theorem congruent (h : x ≡ y [MOD modulus k d Q]) :
    lcmInterval x k ≡ lcmInterval y k [MOD cross k d * Q] := by
  have ht : loss x k * (cross k d * Q) ∣ modulus k d Q :=
    (Nat.mul_dvd_mul_right (Alignment.Sieve.loss_dvd_factorial x k) (cross k d * Q)).trans
      (dvd_mul_left _ _)
  have hp := ShiftShadow.translate (h.of_dvd ht) k
  rw [← recover,← recover,← loss_equal h] at hp
  exact Nat.ModEq.mul_left_cancel' (loss_pos x k).ne' hp

theorem same (hk : 0 < k) (hd : k ≤ d)
    (hx : lcmInterval x k ≡ lcmInterval y k [MOD cross k d])
    (hy : lcmInterval (x + d) k ≡ lcmInterval (y + d) k [MOD cross k d]) :
    retained x k d = retained y k d ∧ common x k d = common y k d := by
  have h₁ : retained x k d = retained y k d := hx.gcd_eq
  refine ⟨h₁,?_⟩
  rw [← meet hk hd,← meet hk hd,h₁,Nat.gcd_comm (retained _ _ _),
    Nat.gcd_comm (retained _ _ _)]
  exact (hy.of_dvd (Nat.gcd_dvd_right _ _)).gcd_eq

def profile (x y k d Q : ℕ) :=
  x ≡ y [MOD Q] ∧
    ∀ t, loss (x+t) k = loss (y+t) k ∧
      lcmInterval (x+t) k ≡ lcmInterval (y+t) k [MOD Q] ∧
      retained (x+t) k d = retained (y+t) k d ∧ common (x+t) k d = common (y+t) k d

theorem preserve (hk : 0 < k) (hd : k ≤ d) (h : x ≡ y [MOD modulus k d Q]) :
    profile x y k d Q := by
  refine ⟨h.of_dvd ((dvd_mul_left Q (cross k d)).trans
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _))),fun t => ?_⟩
  have he := h.add_right t
  exact ⟨loss_equal he,(congruent he).of_dvd (dvd_mul_left _ _),
    same hk hd ((congruent he).of_dvd (dvd_mul_right _ _))
      ((congruent (he.add_right d)).of_dvd (dvd_mul_right _ _))⟩

theorem lift (hk : 0 < k) (hd : k ≤ d) (hQ : 0 < Q) (a H : ℕ) :
    ∃ x, H ≤ x ∧ profile x a k d Q ∧ increases x k d = guaranteed a k d ∧
      ∀ t, loss (a+t) k < loss (a+t+d) k →
        lcmInterval (x+t+d) k < lcmInterval (x+t) k := by
  have hm : 0 < modulus k d Q := Nat.mul_pos (Nat.lcmUpto_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (lcmInterval_pos _ _) hQ))
  obtain ⟨x,hx,he,ht⟩ := realize hk hd hm (fun _ _ h => loss_equal h) a
    (bound k d + 1 + H)
  refine ⟨x,by omega,preserve hk hd he,ht,fun t hl => reverse hk (by omega) ?_⟩
  rwa [loss_equal (he.add_right t),loss_equal ((he.add_right t).add_right d)]

theorem overflow (hk : 2 ≤ k) (hx : 2 * cross k d + d + k + 1 ≤ x) :
    cross k d < lcmInterval x k ∧ ¬RelayBridge.budget x k d := by
  have hp : (x+1).Coprime (x+2) := by
    rw [show x+2 = (x+1)+1 by omega,Nat.coprime_self_add_right]
    simp
  have hl : (x+1)*(x+2) ≤ lcmInterval x k :=
    Nat.le_of_dvd (lcmInterval_pos _ _) (hp.mul_dvd_of_dvd_of_dvd
      (dvd_lcmInterval (by omega) (by omega)) (dvd_lcmInterval (by omega) (by omega)))
  have hc : 0 < cross k d := lcmInterval_pos _ _
  have hh : (x+d+1+k)*cross k d < lcmInterval x k := calc
    _ ≤ (2*x) * cross k d := Nat.mul_le_mul_right _ (by omega)
    _ = x * (2*cross k d) := by ring
    _ ≤ x * x := Nat.mul_le_mul_left _ (by omega)
    _ < (x+1)*(x+2) := by nlinarith
    _ ≤ _ := hl
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hh,fun h => ?_⟩
  exact hh.not_ge ((Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans
    (h.trans (Nat.mul_le_mul_left _ (Nat.gcd_le_right _ hc))))

end Erdos677.RelayLift
