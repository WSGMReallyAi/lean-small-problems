module

public import LeanSmallProblems.FairLatchPay
public import LeanSmallProblems.FairLaunchFinal

/-! Strict group improvement with a labeled stock release on the same face. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

open Tariff Scarf Plateau
variable {b₀ : I → ℕ} {s : ℕ}
  {w : I → ℝ} {p : I → Set G → ℝ}


structure Advance (u : I → Set G → R) (H : I → Set G) (k r : ℕ) (S : Set I)
    (W F Y : I → Set G) (i : I) : Prop where
  low : Feasible W
  paid : Meets u H W
  room : r ≤ (Free W).ncard
  high : Choice u H W k S F Y i
  strong : Improves u W F S

lemma Advance.up (a : Advance u H k r S W F Y i) : Improves u W Y S := by
  intro j g
  rw [← a.high.equal _ g]
  exact a.strong j g

variable [Finite G]

theorem Terms.advance [Finite I] (d : Terms u H k S b₀)
    (hu : ∀ i, StrictMono (u i)) (v : 0 < k) (n : ¬ Solution u k)
    (l : S.ncard ≤ r) (w : Feasible W) (m : Meets u H W) (q : r ≤ (Free W).ncard) :
    ∃ F Y i, Advance u H k r S W F Y i := by
  obtain ⟨X,x,g,t,_⟩ := boost w hu S (l.trans q)
  obtain ⟨F,Y,i,e⟩ := d.choose hu v n x (fun _ ↦ (m _).trans (g _))
    (fun j a ↦ ((hu j).monotone (empty_subset _)).trans_lt (t j a))
  exact ⟨F,Y,i,w,m,q,{e with onSet := fun j a ↦ (g j).trans (e.onSet j a)},
    fun j a ↦ (t j a).trans_le (e.onSet j a)⟩

theorem Advance.active [Fintype I] (a : Advance u H k r S W F Y i)
    (hu : ∀ i, StrictMono (u i)) (d : Terms u H k S b₀)
    (t : ∀ i ∈ S, b₀ i + r ≤ k + 1) (c : ScaleDown u p) (z : ∀ i, 0 ≤ w i)
    (v : (Active w).Nonempty) (s : Active w ⊆ S) (b : BestWith u H p w r W) :
    i ∈ Active w := by
  by_contra o
  obtain ⟨Z,y,m,g,_,l,_⟩ := a.high.pay d hu
  have lt' (j) (e : j ∈ Active w) : u j (W j) < u j (Z j) :=
    (a.up _ (s e)).trans_le (g _ (s e) fun r ↦ o (r ▸ e))
  obtain ⟨j,h⟩ := v
  apply (b Z y m (by have := t i a.high.mem; omega)).not_gt
  refine Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left
    (c.step _ _ _ (lt' j h)) (show 0 < w j from h)⟩
  intro j _
  by_cases e : j ∈ Active w
  · exact mul_le_mul_of_nonneg_left (c.weak _ _ _ (lt' j e).le) (z _)
  have h : w j = 0 := le_antisymm (le_of_not_gt e) (z _)
  rw [h,zero_mul,zero_mul]

end FairMany.Ceiling
