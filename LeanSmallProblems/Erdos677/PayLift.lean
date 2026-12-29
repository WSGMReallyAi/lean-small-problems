module

public import LeanSmallProblems.Erdos677.PayFiber
public import LeanSmallProblems.Erdos677.Resultant

/-!
# 从同一个整数点上的等式到同一对生成元

对过点的本原曲线 F 给出有限判据。条件只比较结式最低非零系数和横坐标。
允许任意数量的分离变量等式。两个方向分别使用结式和直接代入。
-/

@[expose] public section
namespace Erdos677.PayLift
open Polynomial Eliminate PayDivision
open scoped Polynomial.Bivariate
noncomputable section

variable {F G : Bi} {x y : ℕ} {f g : ℚ[X][Y]} {A B : ℤ[X]}

theorem forced (hp : F.IsPrimitive) (hi : Irreducible (F.map embed))
    (hd : 0 < F.natDegree) (hf : atPair x y F = 0) (hg : atPair x y G = 0)
    (ht : (F.resultant G).trailingCoeff.natAbs < x) : F ∣ G := by
  by_contra h
  have hn : ¬ F.map embed ∣ G.map embed :=
    fun hr => h ((hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hr)
  have he := resultant_ne_zero _ _ (hi.coprime_iff_not_dvd.mpr hn)
  have hj : Function.Injective embed := IsFractionRing.injective _ _
  rw [natDegree_map_eq_of_injective hj,natDegree_map_eq_of_injective hj,resultant_map_map] at he
  have hr : F.resultant G ≠ 0 := fun hz => he (by rw [hz,map_zero])
  have hx := Nat.zero_le _ |>.trans_lt ht
  exact ht.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (trailingCoeff_ne_zero.mpr hr))
    (Path.root_dvd hx (obstruction hf hg hd)))

def cast := Int.castRingHom ℚ
def changeBase := Polynomial.mapRingHom cast
def equation (A B : ℤ[X]) : Bi := C A - B.map C

lemma point (A B : ℤ[X]) (x y : ℕ) :
    atPair x y (equation A B) = A.eval (x : ℤ) - B.eval (y : ℤ) := by
  rw [equation,map_sub]
  change eval₂ (evalRingHom (x : ℤ)) (y : ℤ) _ -
    eval₂ (evalRingHom (x : ℤ)) (y : ℤ) _ = _
  have he : (evalRingHom (x : ℤ)).comp C = RingHom.id ℤ := by ext; simp
  rw [eval₂_C,eval₂_map,he,eval₂_id]
  rfl

lemma lift (hd : F ∣ equation A B) (hm : f ∣ F.map changeBase) :
    same f (A.map cast) (B.map cast) := by
  have ht := map_dvd (Polynomial.mapRingHom changeBase) hd
  change F.map changeBase ∣ (equation A B).map changeBase at ht
  have he : changeBase.comp C = (C : ℚ →+* ℚ[X]).comp cast := by
    ext
    simp [changeBase]
  rw [equation,Polynomial.map_sub,map_C,map_map,he,← map_map] at ht
  exact hm.trans ht

lemma read (h : same f (A.map cast) (B.map cast)) (hz : f.evalEval (x : ℚ) y = 0) :
    A.eval (x : ℤ) = B.eval (y : ℤ) := by
  obtain ⟨D,hD⟩ := h
  have he := congrArg (fun H : ℚ[X][Y] => H.evalEval (x : ℚ) y) hD
  rw [evalEval_sub,evalEval_C,evalEval_map_C,evalEval_mul,hz,zero_mul,sub_eq_zero] at he
  apply Int.cast_injective (α := ℚ)
  change cast (A.eval (x : ℤ)) = cast (B.eval (y : ℤ))
  rw [← eval_map_apply,← eval_map_apply]
  simpa [cast] using he

theorem joint (hp : F.IsPrimitive) (hi : Irreducible (F.map embed))
    (hd : 0 < F.natDegree) (hf : atPair x y F = 0)
    (hm : f ∣ F.map changeBase) (hz : f.evalEval (x : ℚ) y = 0)
    (hu : regular f) (hv : regular g) (hs : g ∣ Bivariate.swap f)
    (ha : 0 < A.natDegree) (h₀ : F ∣ equation A B) :
    ∃ P Q : ℚ[X], 0 < P.natDegree ∧ P.natDegree = Q.natDegree ∧
      P.eval (x : ℚ) = Q.eval (y : ℚ) ∧ ∀ U V : ℤ[X],
        (F.resultant (equation U V)).trailingCoeff.natAbs < x →
        (U.eval (x : ℤ) = V.eval (y : ℤ) ↔
          ∃ R : ℚ[X], U.map cast = R.comp P ∧ V.map cast = R.comp Q) := by
  have ha' : 0 < (A.map cast).natDegree :=
    by rw [natDegree_map_eq_of_injective (show Function.Injective cast from Int.cast_injective)]
       exact ha
  obtain ⟨P,Q,hn,he,hr,hh⟩ := PayGenerator.generator hu hv hs (lift h₀ hm) ha'
  refine ⟨P,Q,hn,he,?_,?_⟩
  · obtain ⟨D,hD⟩ := hr
    have ht := congrArg (fun H : ℚ[X][Y] => H.evalEval (x : ℚ) y) hD
    rwa [evalEval_sub,evalEval_C,evalEval_map_C,evalEval_mul,hz,zero_mul,sub_eq_zero] at ht
  intro U V ht
  rw [← hh]
  exact ⟨fun he => lift (forced hp hi hd hf (by rw [point,he,sub_self]) ht) hm,
    fun h => read h hz⟩

end
end Erdos677.PayLift
