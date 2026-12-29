module

public import LeanSmallProblems.Erdos677.AnchorDivision

/-!
# 平面曲线上的两组一元多项式可同时带余除法

在 F 上 A(X) 与 B(Y) 取同一值，P(X) 与 Q(Y) 也取同一值。
若两个除式同次，分别在一元多项式环里做除法，则商和余式各自仍相等。
F 的总次数等于 Y 次数即可，不要求不可约。
-/

@[expose] public section
namespace Erdos677.PayDivision
open Polynomial AnchorDivision
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {F G : K[X][Y]} {A B P Q : K[X]}

def same (F : K[X][Y]) (A B : K[X]) := F ∣ C A - B.map C

structure regular (F : K[X][Y]) : Prop where
  monic : F.Monic
  pos : 0 < F.natDegree
  total : bound F.natDegree F

lemma col (B : K[X]) : bound B.natDegree (B.map C) := by
  intro j
  rw [coeff_map]
  intro h
  rw [natDegree_C,add_zero]
  exact le_of_not_gt (fun ht => h (by rw [coeff_eq_zero_of_natDegree_lt ht,map_zero]))

lemma row (A : K[X]) : bound A.natDegree (C A) := by
  intro j
  cases j <;> simp

lemma normal (hf : regular F) (h : same F A B) : C A = B.map C %ₘ F := by
  have he : (C A) %ₘ F = C A := by
    apply (modByMonic_eq_self_iff hf.monic).mpr
    exact degree_lt_degree (by rw [natDegree_C]; exact hf.pos)
  exact he.symm.trans (modByMonic_eq_of_dvd_sub hf.monic h)

theorem degree_le (hf : regular F) (h : same F A B) : A.natDegree ≤ B.natDegree := by
  have hb := remainder hf.monic hf.total (col B)
  rw [← normal hf h] at hb
  by_cases ha : A = 0
  · simp [ha]
  simpa using hb 0 (by simpa using ha)

lemma turn (hg : G ∣ Bivariate.swap F) (h : same F A B) : same G B A := by
  have ht := (map_dvd Bivariate.swap h : Bivariate.swap F ∣ Bivariate.swap (C A - B.map C))
  rw [map_sub,Bivariate.swap_C,Bivariate.swap_map_C] at ht
  exact hg.trans (dvd_sub_comm.mp ht)

theorem degrees (hf : regular F) (hg : regular G) (ht : G ∣ Bivariate.swap F)
    (h : same F A B) : A.natDegree = B.natDegree :=
  le_antisymm (degree_le hf h) (degree_le hg (turn ht h))

lemma smaller {R S : K[X]} {k : ℕ} (hr : R.natDegree ≤ k) (hs : S.natDegree ≤ k) :
    bound k (C R - S.map C) :=
  bound.sub (fun j hj => (row R j hj).trans hr) (fun j hj => (col S j hj).trans hs)

lemma cancel {T S : K[X][Y]} {k : ℕ} (hf : regular F) (hp : k < P.natDegree)
    (hs : bound k S) (h : F ∣ C P * T - S) : F ∣ T ∧ F ∣ S := by
  have hn : P ≠ 0 := fun e => by simp [e] at hp
  have ht : (C P * (T %ₘ F)) %ₘ F = C P * (T %ₘ F) := by
    apply (modByMonic_eq_self_iff hf.monic).mpr
    rw [degree_C_mul hn]
    exact degree_modByMonic_lt _ hf.monic
  have hd : F ∣ C P * (T %ₘ F) - S := by
    have hw := dvd_add (dvd_mul_of_dvd_right (dvd_modByMonic_sub T F) (C P)) h
    rwa [mul_sub,sub_add_sub_cancel] at hw
  have he := ht.symm.trans (modByMonic_eq_of_dvd_sub hf.monic hd)
  have hb := remainder hf.monic hf.total hs
  rw [← he] at hb
  have hu : F ∣ T := by
    apply (modByMonic_eq_zero_iff_dvd hf.monic).mp
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    change (T %ₘ F).coeff j = (0 : K[X][Y]).coeff j
    rw [coeff_zero]
    by_contra hne
    have hb' := hb j (by rw [coeff_C_mul]; exact mul_ne_zero hn hne)
    rw [coeff_C_mul,natDegree_mul hn hne] at hb'
    omega
  refine ⟨hu,?_⟩
  have hv := dvd_sub (dvd_mul_of_dvd_right hu (C P)) h
  rwa [sub_sub_cancel] at hv

theorem divide (hf : regular F) (ha : same F A B) (hp : same F P Q)
    (hm : 0 < P.natDegree) (he : P.natDegree = Q.natDegree) :
    same F (A / P) (B / Q) ∧ same F (A % P) (B % Q) := by
  have hx := Polynomial.natDegree_mod_lt A hm.ne'
  have hy := Polynomial.natDegree_mod_lt B (by omega : Q.natDegree ≠ 0)
  let k := P.natDegree - 1
  have hd : F ∣ C P * (C (A / P) - (B / Q).map C) - (-(C (A % P) - (B % Q).map C)) := by
    unfold same at ha hp
    have h := dvd_sub ha (dvd_mul_of_dvd_left hp ((B / Q).map C))
    have h₁ : C P * C (A / P) + C (A % P) = C A := by
      rw [← map_mul,← map_add,EuclideanDomain.div_add_mod]
    have h₂ : Q.map C * (B / Q).map C + (B % Q).map C = B.map C := by
      rw [← Polynomial.map_mul,← Polynomial.map_add,EuclideanDomain.div_add_mod]
    rw [← h₁,← h₂] at h
    convert h using 1
    ring
  have hs' : bound k (-(C (A % P) - (B % Q).map C)) := by
    intro j
    rw [coeff_neg,natDegree_neg,neg_ne_zero]
    exact smaller (by unfold k; omega) (by unfold k; omega) j
  obtain ⟨h₁,h₂⟩ := cancel hf (by unfold k; omega) hs' hd
  exact ⟨h₁,dvd_neg.mp h₂⟩

end Erdos677.PayDivision
