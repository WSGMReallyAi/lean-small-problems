module

public import LeanSmallProblems.Erdos677.Path

/-!
# 整系数多项式的高次根多项式部分

对首一、次数 l * s 的 P，每步先放大当前多项式，再消去误差的最高项。
降至 l * (s - 1) 次以下只需整数运算。
-/

@[expose] public section
namespace Erdos677.RootApprox
open Polynomial Finset
noncomputable section

variable {U V P Q : ℤ[X]} {l s : ℕ}

def slope (U V : ℤ[X]) (s : ℕ) := ∑ i ∈ range s, U ^ i * V ^ (s-1-i)

lemma top (hs : 0 < s) (hu : U.natDegree = l) (hv : V.natDegree = l)
    (he : U.leadingCoeff = V.leadingCoeff) (hp : 0 < l) :
    (slope U V s).natDegree = l * (s - 1) ∧
    (slope U V s).leadingCoeff = (s : ℤ) * V.leadingCoeff ^ (s-1) := by
  have h₁ := ne_zero_of_natDegree_gt (show 0 < U.natDegree by omega)
  have h₂ := ne_zero_of_natDegree_gt (show 0 < V.natDegree by omega)
  have ht (i : ℕ) (hi : i ∈ range s) :
      (U ^ i * V ^ (s-1-i)).natDegree = l * (s - 1) := by
    have := mem_range.mp hi
    rw [natDegree_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂),natDegree_pow,natDegree_pow,hu,hv]
    nlinarith [show i+(s-1-i)=s-1 by omega]
  have hc : (slope U V s).coeff (l * (s - 1)) = (s : ℤ) * V.leadingCoeff ^ (s-1) := by
    rw [slope,finsetSum_coeff]
    trans ∑ _ ∈ range s, V.leadingCoeff ^ (s-1)
    · refine sum_congr rfl fun i hi => ?_
      nth_rw 1 [← ht i hi]
      rw [coeff_natDegree,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,he,← pow_add,
        Nat.add_sub_of_le (show i ≤ s-1 from by have := mem_range.mp hi; omega)]
    simp
  have hn : (slope U V s).natDegree = l * (s - 1) := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_sum_le_of_forall_le _ _ (fun i hi => (ht i hi).le)
    rw [hc]
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr h₂))
  exact ⟨hn,by rw [← coeff_natDegree,hn,hc]⟩

lemma cancel (h : U.natDegree = V.natDegree) (hu : 0 < U.natDegree)
    (hc : U.leadingCoeff = V.leadingCoeff) : (U-V).natDegree < U.natDegree := by
  by_cases hz : U-V = 0
  · rwa [hz,natDegree_zero]
  have hn := ne_zero_of_natDegree_gt hu
  have hm := ne_zero_of_natDegree_gt (h ▸ hu : 0 < V.natDegree)
  exact (natDegree_lt_natDegree_iff hz).mpr (degree_sub_lt_left
    (by rw [degree_eq_natDegree hn,degree_eq_natDegree hm,h]) hn hc)

def rem (P Q : ℤ[X]) (s : ℕ) := C (Q.leadingCoeff ^ s) * P - Q ^ s

theorem reduce (hs : 1 < s) (hl : 0 < l) (hq : Q.natDegree = l)
    (hlo : l * (s - 1) ≤ (rem P Q s).natDegree) (hhi : (rem P Q s).natDegree < l * s) :
    ∃ U : ℤ[X], U.natDegree = l ∧ (rem P U s).natDegree < (rem P Q s).natDegree := by
  let R := rem P Q s
  let t := (s : ℤ) * Q.leadingCoeff ^ (s-1)
  let j := R.natDegree - l * (s - 1)
  let V := C t * Q
  let W := C R.leadingCoeff * X ^ j
  let U := V + W
  have hq' := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
  have ht : t ≠ 0 :=
    mul_ne_zero (by positivity) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq'))
  have hr : 0 < R.natDegree := lt_of_lt_of_le (Nat.mul_pos hl (by omega)) hlo
  have hw : W.natDegree = j :=
    natDegree_C_mul_X_pow _ _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hr))
  have hv : V.natDegree = l := by unfold V; rw [natDegree_C_mul ht,hq]
  have hj : W.natDegree < V.natDegree := by
    rw [hw,hv]
    have he : l * s = l * (s - 1)+l := by rw [← Nat.mul_succ,show (s-1).succ = s by omega]
    unfold j R
    omega
  have hu : U.natDegree = l := (natDegree_add_eq_left_of_natDegree_lt hj).trans hv
  have hc : U.leadingCoeff = V.leadingCoeff := leadingCoeff_add_of_degree_lt' (degree_lt_degree hj)
  obtain ⟨h₁,h₂⟩ := top (by omega : 0 < s) hu hv hc hl
  have hv' : V.leadingCoeff = t * Q.leadingCoeff := by
    unfold V; rw [leadingCoeff_mul,leadingCoeff_C]
  have he : rem P U s = C (t^s)*R - slope U V s * W := by
    have heq : slope U V s * W = U^s - V^s := by
      nth_rw 1 [show W = U - V by dsimp [U]; ring]
      exact geom_sum₂_mul U V s
    rw [heq,rem,hc,hv',mul_pow,map_mul]
    unfold V R rem
    rw [mul_pow (C t) Q,← map_pow]
    ring
  have hd : (C (t^s)*R).natDegree = R.natDegree := natDegree_C_mul (pow_ne_zero _ ht)
  refine ⟨U,hu,?_⟩
  rw [he]
  change _ < R.natDegree
  apply lt_of_lt_of_eq _ hd
  refine cancel ?_ (by rw [hd]; exact hr) ?_
  · rw [hd,natDegree_mul (ne_zero_of_natDegree_gt (by rw [h₁]; exact Nat.mul_pos hl (by omega)))
      (leadingCoeff_ne_zero.mp ((show W.leadingCoeff = R.leadingCoeff from
        leadingCoeff_C_mul_X_pow _ _).symm ▸
          leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hr))),h₁,hw]
    exact (Nat.add_sub_of_le hlo).symm
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,h₂,hv',mul_pow t Q.leadingCoeff]
  have ht' : t^s = t^(s-1) * t := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [ht',show W.leadingCoeff = R.leadingCoeff from leadingCoeff_C_mul_X_pow _ _]
  unfold t
  ring


theorem approx (hp : P.Monic) (hs : 1 < s) (hl : 0 < l) (hd : P.natDegree = l * s) :
    ∃ Q : ℤ[X], Q.natDegree = l ∧ (rem P Q s).natDegree < l * (s - 1) := by
  classical
  have hex : ∃ d, ∃ Q : ℤ[X], Q.natDegree = l ∧ (rem P Q s).natDegree = d :=
    ⟨_,X^l,natDegree_X_pow _,rfl⟩
  obtain ⟨Q,hq,he⟩ := Nat.find_spec hex
  have hu : (rem P (X^l) s).natDegree < l * s := by
    have h₁ : P.natDegree = ((X^l : ℤ[X])^s).natDegree := by
      rw [hd,natDegree_pow,natDegree_X_pow]; ring
    have h₂ : P.leadingCoeff = ((X^l : ℤ[X])^s).leadingCoeff := by simp [hp.leadingCoeff]
    simpa [rem,hd] using cancel h₁ (by rw [hd]; exact Nat.mul_pos hl (by omega)) h₂
  refine ⟨Q,hq,?_⟩
  by_contra! hlo
  have hhi : (rem P Q s).natDegree < l * s :=
    lt_of_le_of_lt (he.le.trans (Nat.find_min' hex ⟨X^l,natDegree_X_pow _,rfl⟩)) hu
  obtain ⟨U,hU,ht⟩ := reduce hs hl hq hlo hhi
  exact (Nat.find_min hex (ht.trans_eq he)) ⟨U,hU,rfl⟩

theorem nonzero (hk : 0 < l) (hs : 1 < s) (hq : Q ≠ 0) :
    rem (Path.block l X) Q s ≠ 0 := by
  let R := ∏ i ∈ (Ioc 0 l).erase 1, (X + C (i : ℤ))
  have hp : Path.block l X = (X - C (-1 : ℤ)) * R := by
    have hi : 1 ∈ Ioc 0 l := mem_Ioc.mpr ⟨by decide,hk⟩
    rw [Path.block,← mul_prod_erase _ _ hi]
    simp [R]
  intro h
  have he := sub_eq_zero.mp h
  rw [hp,mul_left_comm] at he
  have hd : X - C (-1 : ℤ) ∣ Q := by
    apply dvd_iff_isRoot.mpr
    have hz := congrArg (eval (-1 : ℤ)) he
    simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,eval_pow] at hz
    exact IsRoot.def.mpr (eq_zero_of_pow_eq_zero hz.symm)
  obtain ⟨U,hu⟩ := hd
  have he' : C (Q.leadingCoeff ^ s) * R = U * Q ^ (s-1) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (-1 : ℤ))
    rw [← mul_assoc _ U,← hu,← pow_succ',Nat.sub_add_cancel (by omega)]
    exact he
  have ht : eval (-1 : ℤ) R ≠ 0 := by
    unfold R; rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_add,eval_X,eval_C]
    have := (mem_erase.mp hi).1
    omega
  have hz := congrArg (eval (-1 : ℤ)) he'
  have hq' : eval (-1 : ℤ) Q = 0 := by rw [hu,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
  rw [eval_mul,eval_C,eval_mul,eval_pow,hq',zero_pow (by omega : s-1 ≠ 0),mul_zero] at hz
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)) ht hz

end
end Erdos677.RootApprox
