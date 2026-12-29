module

public import LeanSmallProblems.Erdos677.PayGenerator
public import LeanSmallProblems.Erdos677.AnchorStrip

/-!
# 分离变量的公共生成元在有限根集上给出等大分块

两个多项式的每个完整纤维都有相同基数。对同一生成元，任意一批
分离变量关系均使用这些纤维。两个根集不要求是连续区间。
-/

@[expose] public section
namespace Erdos677.PayFiber
open Finset Polynomial PayDivision
open AnchorStrip (base)

variable {K : Type*} [Field K] [DecidableEq K]
  {S T : Finset K} {a b c x y : K} {P Q R : K[X]}

def part (S : Finset K) (P : K[X]) (c : K) := S.filter fun x => P.eval x = c

omit [DecidableEq K] in
lemma occurs (ha : a ≠ 0) (hs : R.comp P = C a * base S) (x : K) :
    R.eval (P.eval x) = 0 ↔ x ∈ S := by
  rw [← eval_comp,hs,eval_mul,eval_C,mul_eq_zero,or_iff_right ha]
  exact ⟨fun h => by_contra (fun hn => AnchorStrip.away hn h),AnchorStrip.at_root⟩

lemma roots (ha : a ≠ 0) (hs : R.comp P = C a * base S) (hc : R.eval c = 0)
    (hp : 0 < P.natDegree) :
    (P - C c).Splits ∧ (P - C c).roots = (part S P c).val := by
  have hd : P - C c ∣ C a * base S := by
    obtain ⟨U,hu⟩ := (dvd_iff_isRoot.mpr hc : X - C c ∣ R)
    rw [← hs,hu,mul_comp,sub_comp,X_comp,C_comp]
    exact dvd_mul_right _ _
  have hn : C a * base S ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr ha) (AnchorStrip.monic S).ne_zero
  have he : (P - C c).roots ≤ S.val := by
    have ht := Polynomial.roots.le_of_dvd hn hd
    rwa [roots_C_mul _ ha,AnchorStrip.base,roots_prod_X_sub_C] at ht
  have hz : P - C c ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,natDegree_C] at hp
    omega
  constructor
  · apply Splits.of_dvd _ hn hd
    exact (Splits.C _).mul (Splits.prod fun x _ => Splits.X_sub_C x)
  apply (Multiset.Nodup.ext (Multiset.nodup_of_le he S.nodup) (part S P c).nodup).mpr
  intro x
  rw [mem_roots hz,IsRoot,eval_sub,eval_C,sub_eq_zero,mem_val,part,mem_filter]
  exact ⟨fun h => ⟨(occurs ha hs x).mp (by rw [h,hc]),h⟩,And.right⟩

theorem complete (ha : a ≠ 0) (hs : R.comp P = C a * base S) (hc : R.eval c = 0)
    (hp : 0 < P.natDegree) :
    (part S P c).card = P.natDegree ∧
    P - C c = C P.leadingCoeff * base (part S P c) := by
  obtain ⟨ht,hr⟩ := roots ha hs hc hp
  constructor
  · simpa only [natDegree_sub_C,hr,card_val] using ht.natDegree_eq_card_roots.symm
  have h := ht.eq_prod_roots
  rw [hr,leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [natDegree_C]; exact hp))] at h
  exact h

theorem pair (ha : a ≠ 0) (hb : b ≠ 0) (hs : R.comp P = C a * base S)
    (ht : R.comp Q = C b * base T) (hp : 0 < P.natDegree) (he : P.natDegree = Q.natDegree)
    (hc : R.eval c = 0) (h : P.eval x = Q.eval y) :
    (part S P c).card = P.natDegree ∧ (part T Q c).card = P.natDegree ∧
    P.leadingCoeff * (base (part S P c)).eval x =
      Q.leadingCoeff * (base (part T Q c)).eval y := by
  obtain ⟨hi,hi'⟩ := complete ha hs hc hp
  obtain ⟨hj,hj'⟩ := complete hb ht hc (by omega : 0 < Q.natDegree)
  refine ⟨hi,hj.trans he.symm,?_⟩
  rw [← eval_C (a := P.leadingCoeff) (x := x),← eval_C (a := Q.leadingCoeff) (x := y),
    ← eval_mul,← eval_mul,← hi',← hj',eval_sub,eval_sub,eval_C,eval_C,h]

omit [DecidableEq K] in
theorem labels (ha : a ≠ 0) (hb : b ≠ 0) (hs : R.comp P = C a * base S)
    (ht : R.comp Q = C b * base T) (h : P.eval x = Q.eval y) : x ∈ S ↔ y ∈ T := by
  rw [← occurs ha hs x,← occurs hb ht y,h]

omit [DecidableEq K] in
theorem size (ha : a ≠ 0) (hs : R.comp P = C a * base S) :
    S.card = R.natDegree * P.natDegree := by
  rw [← natDegree_comp,hs,natDegree_C_mul ha,AnchorStrip.degree]

end Erdos677.PayFiber
