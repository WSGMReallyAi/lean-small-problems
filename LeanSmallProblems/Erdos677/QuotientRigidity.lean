module

public import LeanSmallProblems.Erdos677.QuotientStop

/-!
# 大因子落在不同位置时，低次数整式的消失障碍

若每个间距次数的系数多项式在过多不同余数上的值都小于相应模数，
则得到整次幂整除的唯一方式是所有低次项恒等于零。
-/

@[expose] public section
namespace Erdos677.QuotientRigidity
open Finset Polynomial

variable {d u : ℤ} {P Q : ℤ[X]}

def controlled (d u : ℤ) (P : ℤ[X]) :=
  ∃ S : Finset ℤ, P.natDegree < S.card ∧
    ∀ a ∈ S, ∃ q : ℤ, q ∣ d ∧ q ∣ u - a ∧ |P.eval a| < |q|

theorem vanish (hc : controlled d u P) (he : d ∣ P.eval u) : P = 0 := by
  obtain ⟨S,hs,hq⟩ := hc
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S _ hs
  intro a ha
  obtain ⟨q,hd,hu,hv⟩ := hq a ha
  have h₀ := hu.trans (sub_dvd_eval_sub u a P)
  have h₁ := (dvd_sub_right (hd.trans he)).mp h₀
  by_contra hn
  exact hv.not_ge (Int.le_of_dvd (abs_pos.mpr hn) (by simpa using h₁ : |q| ∣ |P.eval a|))

def read (d u : ℤ) : List ℤ[X] → ℤ
  | [] => 0
  | P :: ps => P.eval u + d * read d u ps

theorem all (hd : d ≠ 0) (ps : List ℤ[X]) (hc : ∀ P ∈ ps, controlled d u P)
    (he : d ^ ps.length ∣ read d u ps) : ∀ P ∈ ps, P = 0 := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    rw [read,List.length_cons,pow_succ'] at he
    have hp := vanish (hc P (by simp)) ((dvd_add_left (dvd_mul_right d _)).mp
      ((dvd_mul_right _ _).trans he))
    rw [hp,eval_zero,zero_add] at he
    have ht := ih (fun Q hq => hc Q (by simp [hq])) (Int.dvd_of_mul_dvd_mul_left hd he)
    simpa only [List.forall_mem_cons] using And.intro hp ht

theorem quadratic (hd : d ≠ 0) (c : ℤ) (S : Finset ℤ) (hs : 3 ≤ S.card)
    (hp : P.natDegree ≤ 2) (hh : Q.natDegree ≤ 1)
    (hc : ∀ a ∈ S, ∃ q : ℤ, q ∣ d ∧ q ∣ u - a ∧
      |P.eval a| < |q| ∧ |Q.eval a| < |q|) :
    d ^ 2 ∣ P.eval u + d * Q.eval u + d ^ 2 * c ↔ P = 0 ∧ Q = 0 := by
  rw [dvd_add_left (dvd_mul_right _ _)]
  constructor
  · intro he
    have hv : controlled d u P ∧ controlled d u Q := by
      constructor
      · refine ⟨S,by omega,fun a ha => ?_⟩
        obtain ⟨q,hq,hu,hm,-⟩ := hc a ha
        exact ⟨q,hq,hu,hm⟩
      refine ⟨S,by omega,fun a ha => ?_⟩
      obtain ⟨q,hq,hu,-,hm⟩ := hc a ha
      exact ⟨q,hq,hu,hm⟩
    have ht := all (u := u) hd [P,Q] (by simp [hv.1,hv.2]) (by simpa [read] using he)
    exact ⟨ht P (by simp),ht Q (by simp)⟩
  rintro ⟨rfl,rfl⟩
  simp

end Erdos677.QuotientRigidity
