module

public import LeanSmallProblems.FairTariffSwap

/-! Drop the two distinguished bundles, make strict payments in
their places, then exchange other packages freely in pairs. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain

open Classical in
noncomputable def pay (X : I → Set G) (i : I) (B : Set G) (l : I) :=
  if l = i then B else X l

lemma pay_here : pay X i B i = B := by simp [pay]
lemma pay_away (n : l ≠ i) : pay X i B l = X l := by simp [pay,n]

lemma pay_meet (x : Meets u F X) (t : u i (F i) < u i B) : Meets u F (pay X i B) := by
  intro l
  by_cases h : l = i
  · rw [h,pay_here]
    exact t.le
  rw [pay_away h]
  exact x _

variable [Fintype I]

lemma Price.pay (c : Price u F v) (X : I → Set G)
    (t : u i (F i) < u i B) (l : I) :
    charge u F v l (Tariff.pay X i B l) ≤ charge u F v l (X l) := by
  by_cases h : l = i
  · rw [h,pay_here,charge_high t]
    exact charge_pos c.nonnegative _ _
  rw [pay_away h]

variable [Finite G]

lemma pay_count (x : Partitioned X) (i : I) (B : Set G) :
    (∑ l, (pay X i B l).ncard) + (X i).ncard = Nat.card G + B.ncard := by
  classical
  have g := x.sum_sizes
  have h : ∑ l ∈ Finset.univ.erase i, (pay X i B l).ncard =
      ∑ l ∈ Finset.univ.erase i, (X l).ncard :=
    Finset.sum_congr rfl fun l t ↦ by rw [pay_away (Finset.mem_erase.mp t).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),pay_here,h]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at g
  omega

theorem Table.replace (c : Table u P F V v) (hu : ∀ r, StrictMono (u r))
    (a : u j (F j) < u j A) (b : u i (F i) < u i B)
    (g : Fits (pay (V i) i B) (pay (V j) j A) D) :
    A.ncard + B.ncard = (V i i).ncard + (V j j).ncard := by
  have d := c.price.flip_total hu (c.eq i) (c.eq j) (pay_meet (c.family.base i) b)
    (pay_meet (c.family.base j) a) g (fun l ↦ add_le_add
      (c.price.pay _ b l) (c.price.pay _ a l))
  have := pay_count (c.family.rows i).1 i B
  have := pay_count (c.family.rows j).1 j A
  omega

end FairMany.Tariff
