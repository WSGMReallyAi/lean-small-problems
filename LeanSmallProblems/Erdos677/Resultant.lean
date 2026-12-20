module

public import LeanSmallProblems.Erdos677.Path

/-!
# 低次辅助多项式的结式

在整数多项式环构造结式。从分式域上的不可约性推导它非零。
只须控制最低次非零系数，无需预设整个结式的高度。
-/

@[expose] public section
namespace Erdos677.Eliminate
open Polynomial Finset Period
noncomputable section

abbrev Bi := Polynomial (Polynomial ℤ)
abbrev K := FractionRing (Polynomial ℤ)
def embed := algebraMap (Polynomial ℤ) K
def atPair (m n : ℕ) : Bi →+* ℤ := eval₂RingHom (evalRingHom (m : ℤ)) (n : ℤ)
def curve (k A B : ℕ) : Bi :=
  C (Path.block k X * C (A : ℤ)) - (Path.block k X * C (B : ℤ)).map C

theorem value (m n k A B : ℕ) :
    atPair m n (curve k A B) = (prodI m k : ℤ) * A - (prodI n k : ℤ) * B := by
  rw [curve,map_sub]
  change eval₂ (evalRingHom (m : ℤ)) (n : ℤ) _ -
    eval₂ (evalRingHom (m : ℤ)) (n : ℤ) _ = _
  have hi : (evalRingHom (m : ℤ)).comp C = RingHom.id ℤ := by
    ext z
    simp
  rw [eval₂_C,eval₂_map,hi,eval₂_id]
  change eval (m : ℤ) _ - _ = _
  rw [eval_mul,eval_mul,eval_C,eval_C,Path.value (eval_X (x := (m : ℤ))),
    Path.value (eval_X (x := (n : ℤ)))]

variable {m n k : ℕ} {F G : Bi}

theorem on_curve (he : lcmInterval m k = lcmInterval n k) :
    atPair m n (curve k (coef n m k) (coef m n k)) = 0 := by
  rw [value,sub_eq_zero]
  exact_mod_cast (exact_ratio m n k).mp he

theorem res_ne (hir : Irreducible (F.map embed)) (hg : G ≠ 0)
    (hd : G.natDegree < F.natDegree) : F.resultant G ≠ 0 := by
  have hi : Function.Injective embed := IsFractionRing.injective _ _
  have hn : G.map embed ≠ 0 :=
    fun h ↦ hg (Polynomial.map_injective embed hi (h.trans (Polynomial.map_zero _).symm))
  have hc : IsCoprime (F.map embed) (G.map embed) := by
    apply hir.coprime_iff_not_dvd.mpr
    intro h
    have he := natDegree_le_of_dvd h hn
    rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi] at he
    exact hd.not_ge he
  have ht := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,resultant_map_map] at ht
  exact fun h ↦ ht (by rw [h,map_zero])

theorem obstruction (hf : atPair m n F = 0) (hg : atPair m n G = 0)
    (hd : 0 < F.natDegree) : (F.resultant G).eval (m : ℤ) = 0 := by
  obtain ⟨p,q,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
  have hh := congrArg (atPair m n) h
  rw [map_add,map_mul,map_mul,hf,hg,zero_mul,zero_mul,add_zero] at hh
  change 0 = eval₂ (evalRingHom (m : ℤ)) (n : ℤ) (C _) at hh
  rw [eval₂_C] at hh
  exact hh.symm

theorem avoid_dvd (hm : 0 < m) (hf : atPair m n F = 0) (hd : 0 < F.natDegree)
    (hn : ¬m ∣ (F.resultant G).trailingCoeff.natAbs) : atPair m n G ≠ 0 :=
  fun he ↦ hn (Path.root_dvd hm (obstruction hf he hd))

theorem avoid (hm : 0 < m) (hf : atPair m n F = 0) (hir : Irreducible (F.map embed))
    (hg : G ≠ 0) (hd : G.natDegree < F.natDegree)
    (ht : (F.resultant G).trailingCoeff.natAbs < m) : atPair m n G ≠ 0 := by
  intro he
  have hb := Path.root_dvd hm (obstruction hf he (by omega))
  exact ht.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr
    (trailingCoeff_ne_zero.mpr (res_ne hir hg hd))) hb)

end
end Erdos677.Eliminate
