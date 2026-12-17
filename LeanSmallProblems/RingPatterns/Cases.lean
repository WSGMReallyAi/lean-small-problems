module
public import LeanSmallProblems.RingPatterns.Orders
import Mathlib.Tactic.FinCases

/-! 推论 5。按论文表格从上到下编号 0 至 5，每行给出 A、B₁/B₂、U、V 的真值。 -/
@[expose] public section
namespace RingPatterns

variable {T : Type} [CommRing T]

structure Flags where
  nil : Bool
  prod : Bool
  ann : Bool
  image : Bool
  deriving DecidableEq

def cases5 : Fin 6 → Flags :=
  ![⟨false,true,false,false⟩, ⟨false,true,true,true⟩,
    ⟨true,false,false,false⟩, ⟨true,false,true,false⟩, ⟨true,false,true,true⟩,
    ⟨true,true,true,true⟩]

structure Describes (T : Type) [CommRing T] (f : Flags) : Prop where
  nil : SquareZero T ↔ f.nil
  prod : ZProduct T ↔ f.prod
  ann : LargeAnn T ↔ f.ann
  image : LargeImage T ↔ f.image

theorem Describes.tests {f : Flags} (h : Describes T f) :
    (Occurs T testA ↔ f.nil) ∧ (Occurs T testB₁ ↔ f.prod) ∧
    (Occurs T testB₂ ↔ f.prod) ∧ (Occurs T testU ↔ f.ann) ∧ (Occurs T testV ↔ f.image) :=
  ⟨lemma2_A.trans h.nil,lemma2_B₁.trans h.prod,lemma2_B₂.trans h.prod,
    criterion_U.trans h.ann,criterion_V.trans h.image⟩

theorem no_product_square (h : RegularPair T) (hz : ¬ ZProduct T) : SquareZero T := by
  obtain ⟨a,b,ha,hb,e⟩ := h.pair
  have d : ZD a := ⟨b,hb,e⟩
  exact ⟨a,ha,by by_contra ne; exact hz ⟨a,a,d,d,ne⟩⟩

theorem square_large (h : RegularPair T) (hz : ZProduct T) (hs : SquareZero T) :
    LargeImage T := by
  by_contra hv
  obtain ⟨t,ht,t2⟩ := hs
  obtain ⟨a,c,da,dc,ac⟩ := id hz
  -- 直接使用九阶坐标：若没有大像，所有零因子均湮灭 t。
  have kill (x : T) (d : ZD x) : t*x = 0 := by
    by_contra ne
    obtain ⟨j,hj⟩ := image_small h hv (left_ne_zero_of_mul
      (show x*t ≠ 0 by rwa [mul_comm])) d t
    have e : x*t*t = 0 := by rw [mul_assoc,t2,mul_zero]
    fin_cases j
    · exact ne ((mul_comm _ _).trans hj.symm)
    · change x = x*t at hj
      rw [← hj] at e
      exact ne ((mul_comm _ _).trans e)
    · change -x = x*t at hj
      rw [← hj,neg_mul,neg_eq_zero] at e
      exact ne ((mul_comm _ _).trans e)
  have u := (nine_iff h).mp (product_nine h hz hv)
  have g : Four t (-t) a := by
    have tt : t ≠ -t := fun e => ht (h.two t (by
      rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e.symm))
    have tc := kill c dc
    exact ⟨ht,neg_ne_zero.mpr ht,left_ne_zero_of_mul ac,tt,
      by rintro rfl; contradiction, fun e => ac (by rw [← e,neg_mul,tc,neg_zero])⟩
  exact u ⟨t,t,-t,a,ht,g,t2,by rw [mul_neg,t2,neg_zero],kill a da⟩

def Row (h : RegularPair T) (i : Fin 6) : Prop :=
  ![¬ SquareZero T ∧ Nine T, ¬ SquareZero T ∧ ¬ Nine T,
    ¬ ZProduct T ∧ Nine T,
    ∃ hz : ¬ ZProduct T, ¬ Nine T ∧ Three (T ⧸ zeroIdeal h hz),
    ∃ hz : ¬ ZProduct T, ¬ Three (T ⧸ zeroIdeal h hz),
    SquareZero T ∧ ZProduct T] i

theorem corollary5 (h : RegularPair T) : ∃ i, Row h i ∧ Describes T (cases5 i) := by
  have u := nine_iff h
  have v : LargeImage T → LargeAnn T := image_ann
  by_cases hz : ZProduct T
  · by_cases hs : SquareZero T
    · have hv := square_large h hz hs
      refine ⟨5,⟨hs,hz⟩,?_⟩
      constructor <;> simp [cases5,hs,hz,hv,v hv]
    · by_cases hn : Nine T
      · have hu := u.mp hn
        refine ⟨0,⟨hs,hn⟩,?_⟩
        constructor <;> simp [cases5,hs,hz,hu,mt v hu]
      · have hv : LargeImage T := by by_contra hv; exact hn (product_nine h hz hv)
        refine ⟨1,⟨hs,hn⟩,?_⟩
        constructor <;> simp [cases5,hs,hz,hv,v hv]
  · have hs := no_product_square h hz
    have k := quotient_three h hz
    by_cases hn : Nine T
    · have hu := u.mp hn
      refine ⟨2,⟨hz,hn⟩,?_⟩
      constructor <;> simp [cases5,hs,hz,hu,mt v hu]
    · have hu : LargeAnn T := by by_contra he; exact hn (u.mpr he)
      by_cases hv : LargeImage T
      · refine ⟨4,⟨hz,fun e => k.mp e hv⟩,?_⟩
        constructor <;> simp [cases5,hs,hz,hu,hv]
      · refine ⟨3,⟨hz,hn,k.mpr hv⟩,?_⟩
        constructor <;> simp [cases5,hs,hz,hu,hv]

end RingPatterns
