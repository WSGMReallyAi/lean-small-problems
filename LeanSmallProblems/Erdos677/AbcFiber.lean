module

public import LeanSmallProblems.Erdos677.ContactBarrier
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# 曲线上恒成立的平方整除所需的次数

P(X) = Q(Y)。若无重根多项式 J(X) 在坐标环中被 H(Y)² 整除，
则 H 的每个根都是 Q 的临界点，且每个不同的像都强制一条完整的纤维。
-/

@[expose] public section
namespace Erdos677.AbcFiber
open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] {P Q H J : K[X]} {y : K}

def Transfers (P Q H J : K[X]) : Prop :=
  ∃ U V : Polynomial K[X], C J = H.map C ^ 2 * U + (C P - Q.map C) * V

lemma divide (D : K[X]) : C P - Q.map C ∣ C (D.comp P) - (D.comp Q).map C := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,add_comp,map_add,Polynomial.map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,C_mul_comp,C_mul_comp,pow_comp,pow_comp,X_comp,X_comp,
      map_mul,map_pow,Polynomial.map_mul,Polynomial.map_pow,map_C,← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ n) _

theorem construct {D : K[X]} (hh : H ^ 2 ∣ D.comp Q) (hd : D.comp P ∣ J) :
    Transfers P Q H J := by
  obtain ⟨u,hu⟩ := hh
  obtain ⟨v,hv⟩ := hd
  obtain ⟨w,hw⟩ := divide (P := P) (Q := Q) D
  refine ⟨u.map C * C v,w * C v,?_⟩
  rw [hu,Polynomial.map_mul,Polynomial.map_pow] at hw
  rw [hv,map_mul,sub_eq_iff_eq_add.mp hw]
  ring

lemma evals (ht : Transfers P Q H J) (hy : H.eval y = 0) :
    ∃ v t : K[X], J = (P - C (Q.eval y)) * v ∧
      C (Q.derivative.eval y) * v = (P - C (Q.eval y)) * t := by
  obtain ⟨U,V,h⟩ := ht
  have h₀ := congrArg (fun f : Polynomial K[X] => f.eval (C y)) h
  have h₁ := congrArg (fun f : Polynomial K[X] => f.derivative.eval (C y)) h
  refine ⟨V.eval (C y),V.derivative.eval (C y),?_,?_⟩
  · simpa only [eval_C,eval_add,eval_sub,eval_mul,eval_pow,eval_map_apply,hy,map_zero,
      zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] using h₀
  simp only [sq,map_add,map_sub,derivative_C,derivative_mul,derivative_map,
    eval_C,eval_add,eval_sub,eval_mul,eval_map_apply,hy,map_zero,eval_zero,
    zero_mul,mul_zero,zero_add,zero_sub,eval_neg,neg_mul] at h₁
  exact sub_eq_zero.mp (by linear_combination h₁)

lemma fiber (ht : Transfers P Q H J) (hy : H.eval y = 0) :
    P - C (Q.eval y) ∣ J := by
  obtain ⟨v,_,he,_⟩ := evals ht hy
  exact ⟨v,he⟩

theorem critical (hp : 0 < P.natDegree) (hj : Squarefree J)
    (ht : Transfers P Q H J) (hy : H.eval y = 0) :
    Q.derivative.eval y = 0 ∧ Squarefree (P - C (Q.eval y)) := by
  refine ⟨?_,hj.squarefree_of_dvd (fiber ht hy)⟩
  obtain ⟨v,t,he,hv⟩ := evals ht hy
  by_contra hn
  have hd : P - C (Q.eval y) ∣ v := by
    refine ⟨C (Q.derivative.eval y)⁻¹ * t,?_⟩
    rw [mul_left_comm,← hv,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
  have hu := hj _ (show (P - C (Q.eval y)) * (P - C (Q.eval y)) ∣ J by
    rw [he]
    exact mul_dvd_mul_left _ hd)
  have hd₀ := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_sub_C] at hd₀
  exact hp.ne' hd₀

lemma apart {a b : K} (h : a ≠ b) : IsCoprime (P - C a) (P - C b) := by
  refine ⟨-C (a-b)⁻¹,C (a-b)⁻¹,?_⟩
  calc
    _ = C (a-b)⁻¹ * C (a-b) := by rw [map_sub]; ring
    _ = 1 := by rw [← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h),map_one]

theorem forced {S : Finset K} (ht : Transfers P Q H J)
    (hs : ∀ z ∈ S, ∃ y, H.eval y = 0 ∧ Q.eval y = z) : (∏ z ∈ S, (P - C z)) ∣ J := by
  apply Finset.prod_dvd_of_coprime (fun _ _ _ _ h => apart h)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hs z hz
  exact fiber ht hy

lemma repeats (hy : Q.derivative.eval y = 0) :
    (X - C y) ^ 2 ∣ Q - C (Q.eval y) := by
  obtain ⟨L,hL⟩ := (show X - C y ∣ Q - C (Q.eval y) from X_sub_C_dvd_sub_C_eval)
  have ht := congrArg (fun f : K[X] => f.derivative.eval y) hL
  have hz : L.eval y = 0 := by simpa [derivative_mul,hy] using ht.symm
  rw [sq,hL]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hz)

theorem classify [DecidableEq K] (T : Finset K) (hp : 0 < P.natDegree)
    (hj : Squarefree J) :
    Transfers P Q (∏ y ∈ T, (X - C y)) J ↔
      (∀ y ∈ T, Q.derivative.eval y = 0) ∧
      (∏ z ∈ T.image (fun y => Q.eval y), (P - C z)) ∣ J := by
  constructor
  · intro ht
    have hy (y : K) (h : y ∈ T) : (∏ a ∈ T, (X - C a)).eval y = 0 :=
      dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a => X - C a) h)
    refine ⟨fun y h => (critical hp hj ht (hy y h)).1,forced ht ?_⟩
    intro z hz
    obtain ⟨y,h,rfl⟩ := mem_image.mp hz
    exact ⟨y,hy y h,rfl⟩
  rintro ⟨ht,hd⟩
  let S := T.image (fun y => Q.eval y)
  apply construct (D := ∏ z ∈ S, (X - C z))
  · simp only [Polynomial.prod_comp,sub_comp,X_comp,C_comp,← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime (fun _ _ _ _ h => (apart h).pow)
    intro y hy
    exact (repeats (ht y hy)).trans (Finset.dvd_prod_of_mem (fun z => Q - C z)
      (mem_image_of_mem (fun a => Q.eval a) hy))
  simpa only [Polynomial.prod_comp,sub_comp,X_comp,C_comp] using hd

theorem degree {S : Finset K} (hp : 0 < P.natDegree) (hj : J ≠ 0) (ht : Transfers P Q H J)
    (hs : ∀ z ∈ S, ∃ y, H.eval y = 0 ∧ Q.eval y = z) :
    S.card * P.natDegree ≤ J.natDegree := by
  have h := natDegree_le_of_dvd (forced ht hs) hj
  have hn (z : K) (_ : z ∈ S) : P - C z ≠ 0 := by
    intro he
    have hd : (P - C z).natDegree = 0 := by rw [he,natDegree_zero]
    rw [natDegree_sub_C] at hd
    exact hp.ne' hd
  simpa only [natDegree_prod S _ hn,natDegree_sub_C,sum_const,smul_eq_mul] using h

end
end Erdos677.AbcFiber
