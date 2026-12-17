module
public import LeanSmallProblems.RingPatterns.Primes
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.FinCases

/-! 推论 5 表中六行的实例。第四行把常数项与两个一次项系数分开，
采用平凡平方零扩张，乘法即截去二次及更高次项。 -/
@[expose] public section
namespace RingPatterns
open TrivSqZeroExt

abbrev Truncated := TrivSqZeroExt (ZMod 3) (ZMod 3 × ZMod 3)

private instance : DecidableEq Truncated :=
  inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3 × ZMod 3))

private theorem zd_fst {a : Truncated} (ha : ZD a) : a.fst = 0 := by
  by_contra g
  have u : IsUnit a := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr g)
  obtain ⟨b,hb,e⟩ := ha
  exact hb (u.mul_right_eq_zero.mp e)

private theorem killed {a : Truncated} (ha : ZD a) {b : Truncated} (e : b.fst = 0) :
    a * b = 0 := by
  apply TrivSqZeroExt.ext <;> simp [zd_fst ha,e]

theorem truncated_example : RegularPair Truncated ∧ Describes Truncated (cases5 3) := by
  let a : Truncated := inr (1,0)
  let b : Truncated := inr (0,1)
  have ha : a ≠ 0 := by decide +kernel
  have h : RegularPair Truncated := by
    refine ⟨fun x => ?_,a,a,ha,ha,inr_mul_inr _ _ _⟩
    have u : IsUnit (2 : Truncated) := isUnit_iff_isUnit_fst.mpr
      (isUnit_iff_ne_zero.mpr (by decide +kernel))
    exact u.mul_right_eq_zero.mp
  have hz : ¬ ZProduct Truncated := by
    rintro ⟨x,y,hx,hy,g⟩
    exact g (killed hx (zd_fst hy))
  have hu : LargeAnn Truncated := by
    refine ⟨a,a,-a,b,ha,?_,?_,?_,?_⟩
    · unfold Four; decide +kernel
    all_goals decide +kernel
  have hv : ¬ LargeImage Truncated := by
    rintro ⟨x,r,s,t,hx,hr,hs,ht,rs,rt,st⟩
    have inj (i j : Truncated) (e : i.fst = j.fst) : x*i = x*j := by
      rw [← sub_eq_zero, ← mul_sub]
      exact killed hx (by simp [e])
    have pigeon : ∀ i j k : ZMod 3, i = 0 ∨ j = 0 ∨ k = 0 ∨ i = j ∨ i = k ∨ j = k :=
      by decide +kernel
    rcases pigeon r.fst s.fst t.fst with e|e|e|e|e|e
    · exact hr (killed hx e)
    · exact hs (killed hx e)
    · exact ht (killed hx e)
    · exact rs (inj _ _ e)
    · exact rt (inj _ _ e)
    · exact st (inj _ _ e)
  refine ⟨h,?_⟩
  constructor <;> simp [cases5,no_product_square h hz,hz,hu,hv]

theorem example27 : RegularPair (ZMod 27) ∧ Describes (ZMod 27) (cases5 5) := by
  have h : RegularPair (ZMod 27) :=
    ⟨by decide +kernel,3,9,by decide,by decide,by decide⟩
  have hs : SquareZero (ZMod 27) := ⟨9,by decide,by decide⟩
  have d : ZD (3 : ZMod 27) := ⟨9,by decide,by decide⟩
  have z : ZProduct (ZMod 27) := ⟨3,3,d,d,by decide⟩
  have v := square_large h z hs
  refine ⟨h,?_⟩
  constructor <;> simp [cases5,hs,z,v,image_ann v]

theorem all_six (i : Fin 6) :
    ∃ (T : Type) (_ : CommRing T), RegularPair T ∧ Describes T (cases5 i) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3 : 3 ≠ (2 : ℕ) := by decide
  have h5 : 5 ≠ (2 : ℕ) := by decide
  fin_cases i
  · exact ⟨Sp 3, inferInstance, regular_Sp h3, (prime_flags h3).2⟩
  · exact ⟨Sp 5, inferInstance, regular_Sp h5, (prime_flags h5).2⟩
  · exact ⟨Rp 3, inferInstance, regular_Rp h3, (prime_flags h3).1⟩
  · exact ⟨Truncated, inferInstance, truncated_example⟩
  · exact ⟨Rp 5, inferInstance, regular_Rp h5, (prime_flags h5).1⟩
  · exact ⟨ZMod 27, inferInstance, example27⟩

end RingPatterns
