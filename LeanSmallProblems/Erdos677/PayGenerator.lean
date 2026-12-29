module

public import LeanSmallProblems.Erdos677.PayDivision

/-!
# 同一条平面曲线上的全部分离变量恒等式

只要存在非常数的 A(X) = B(Y)，选一对最小正次数的 P,Q。
则每一对 A,B 恰好是同一多项式分别复合 P,Q 所得。
-/

@[expose] public section
namespace Erdos677.PayGenerator
open Polynomial PayDivision
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {F G : K[X][Y]} {A B P Q : K[X]}

lemma constants (hf : regular F) (ha : same F A B)
    (h₁ : A.natDegree = 0) (h₂ : B.natDegree = 0) :
    ∃ a : K, A = C a ∧ B = C a := by
  obtain ⟨a,ha'⟩ : ∃ a, A = C a := ⟨_,eq_C_of_natDegree_eq_zero h₁⟩
  obtain ⟨b,hb'⟩ : ∃ b, B = C b := ⟨_,eq_C_of_natDegree_eq_zero h₂⟩
  subst A B
  have he := normal hf ha
  rw [map_C,(modByMonic_eq_self_iff hf.monic).mpr (degree_lt_degree
    (by rw [natDegree_C]; exact hf.pos))] at he
  exact ⟨a,rfl,(C_injective he).symm⟩

lemma compose (hp : same F P Q) (R : K[X]) : same F (R.comp P) (R.comp Q) := by
  induction R using Polynomial.induction_on' with
  | add R S hr hs =>
    unfold same at *
    rw [add_comp,add_comp,map_add,Polynomial.map_add,add_sub_add_comm]
    exact dvd_add hr hs
  | monomial n a =>
    unfold same at *
    rw [← C_mul_X_pow_eq_monomial,mul_comp,mul_comp,C_comp,C_comp,pow_comp,pow_comp,
      X_comp,X_comp,map_mul,map_pow,Polynomial.map_mul,map_C,Polynomial.map_pow,← mul_sub]
    exact dvd_mul_of_dvd_right (hp.trans (sub_dvd_pow_sub_pow _ _ n)) _

theorem factor (hf : regular F) (hg : regular G) (ht : G ∣ Bivariate.swap F)
    (hp : same F P Q) (hm : 0 < P.natDegree)
    (hmin : ∀ U V, same F U V → 0 < U.natDegree → P.natDegree ≤ U.natDegree)
    {A B : K[X]} (h : same F A B) : ∃ R : K[X], A = R.comp P ∧ B = R.comp Q := by
  have he := degrees hf hg ht hp
  by_cases ha : A.natDegree = 0
  · obtain ⟨a,ha,hb⟩ := constants hf h ha ((degrees hf hg ht h).symm.trans ha)
    exact ⟨C a,by rw [C_comp,ha],by rw [C_comp,hb]⟩
  obtain ⟨hd,hr⟩ := divide hf h hp hm he
  have hr' : (A % P).natDegree = 0 := by
    by_contra hn
    exact (Polynomial.natDegree_mod_lt A hm.ne').not_ge (hmin _ _ hr (Nat.pos_of_ne_zero hn))
  obtain ⟨a,ha',hb'⟩ := constants hf hr hr' ((degrees hf hg ht hr).symm.trans hr')
  obtain ⟨R,hr₁,hr₂⟩ := factor hf hg ht hp hm hmin hd
  refine ⟨X * R + C a,?_,?_⟩
  · rw [add_comp,mul_comp,X_comp,C_comp,← hr₁,← ha',EuclideanDomain.div_add_mod]
  rw [add_comp,mul_comp,X_comp,C_comp,← hr₂,← hb',EuclideanDomain.div_add_mod]
termination_by A.natDegree
decreasing_by
  by_cases hz : A / P = 0
  · simp [hz,Nat.pos_of_ne_zero ha]
  have hq : 0 < P.degree := by
    simpa using degree_lt_degree (show (1 : K[X]).natDegree < P.natDegree by simpa using hm)
  exact natDegree_lt_natDegree hz (Polynomial.degree_div_lt
    (fun hn => ha (by rw [hn,natDegree_zero])) hq)

theorem generator (hf : regular F) (hg : regular G) (ht : G ∣ Bivariate.swap F)
    (h : same F A B) (ha : 0 < A.natDegree) :
    ∃ P Q : K[X], 0 < P.natDegree ∧ P.natDegree = Q.natDegree ∧ same F P Q ∧
      ∀ U V, same F U V ↔ ∃ R : K[X], U = R.comp P ∧ V = R.comp Q := by
  classical
  have hx : ∃ d : ℕ, ∃ P Q, same F P Q ∧ 0 < P.natDegree ∧ P.natDegree = d :=
    ⟨_,A,B,h,ha,rfl⟩
  obtain ⟨P,Q,hp,hm,he⟩ := Nat.find_spec hx
  have hmin (U V : K[X]) (hs : same F U V) (hu : 0 < U.natDegree) :
      P.natDegree ≤ U.natDegree := he.trans_le (Nat.find_min' hx ⟨U,V,hs,hu,rfl⟩)
  refine ⟨P,Q,hm,degrees hf hg ht hp,hp,fun U V =>
    ⟨factor hf hg ht hp hm hmin,?_⟩⟩
  rintro ⟨R,rfl,rfl⟩
  exact compose hp R

end Erdos677.PayGenerator
