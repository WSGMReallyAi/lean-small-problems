module

public import LeanSmallProblems.FairLatchLayer

/-! The full strict group and every proper subgroup obey different stock bounds. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

open Tariff Scarf Plateau
variable {b₀ : I → ℕ} {s : ℕ}
  {w : I → ℝ} {p : I → Set G → ℝ}


lemma Layer.top (x : Layer u H X k r S) (s : S.Nonempty) :
    ∃ Y, Feasible Y ∧ Meets u X Y ∧ Improves u X Y S := by
  obtain ⟨i,e⟩ := s
  obtain ⟨W,F,Y,a,m⟩ := x.row i e
  refine ⟨Y,a.high.hold.part.1,?_,fun j h ↦ (m j).trans_lt (a.up _ h)⟩
  intro j
  by_cases h : j ∈ S
  · exact (m j).trans (a.up j h).le
  rw [x.off j h,← a.high.off j h]
  exact a.high.hold.base j

variable [Finite G]

theorem Layer.less (x : Layer u H X k r S) (d : Terms u H k S b₀)
    (hu : ∀ i, StrictMono (u i)) (e : i ∈ S) :
    ∃ Y, Feasible Y ∧ Meets u H Y ∧ Improves u X Y (S \ {i}) ∧
      (Y i).ncard ≤ b₀ i ∧ k + 1 ≤ (Free Y).ncard + b₀ i := by
  obtain ⟨W,F,Z,a,h⟩ := x.row i e
  obtain ⟨Y,y,g,j,v,l,_⟩ := a.high.pay d hu
  exact ⟨Y,y,g,fun q f ↦ ((h q).trans_lt (a.up q f.1)).trans_le (j q f.1 f.2),v,l⟩

theorem Layer.band [Finite I] (x : Layer u H X k r S) (s : S.Nonempty)
    (hu : ∀ i, StrictMono (u i)) :
    ∃ t, Domain.L u X univ S ∅ t ∧ t < r ∧ r ≤ t + S.ncard ∧
      Space.Room u X r ∧ Space.Cap u X (t + S.ncard) := by
  obtain ⟨t,g⟩ := Domain.level (Domain.all_can.mpr (x.top s))
  obtain ⟨Y,y,c,f⟩ := g.realize
  obtain ⟨v,m⟩ := Domain.all_pay.mp y
  have cap : Space.Cap u X (t + S.ncard) := by
    intro W w p
    by_contra! u'
    obtain ⟨Z,z,a,b,h⟩ := boost_reserve hu w (S := S) (b := t + 1) (by omega)
    exact Nat.not_succ_le_self t (g.top _ (Domain.can_iff.mpr ⟨Z,
      Domain.all_pay.mpr ⟨z,fun j ↦ (p _).trans (a _)⟩,fun j e ↦
        ⟨mem_univ _,(p _).trans_lt (b _ e)⟩,h⟩))
  obtain ⟨i,q⟩ := s
  obtain ⟨W,_,_,p,e⟩ := x.row i q
  refine ⟨t,g,?_,p.room.trans (cap W p.low e),⟨W,p.low,e,p.room⟩,cap⟩
  exact f ▸ x.limit Y v (fun j ↦ (x.base j).trans (m j)) (fun j h ↦ (c h).2)

theorem Layer.cost [Fintype I] (x : Layer u H X k r S) (d : Terms u H k S b₀)
    (hu : ∀ i, StrictMono (u i)) (e : i ∈ S) :
    ∃ Y, Feasible Y ∧ Meets u H Y ∧ Improves u X Y (S \ {i}) ∧
      (∑ j, (Y j).ncard) + k + 1 ≤ Nat.card G + b₀ i ∧
      ∀ Z, Feasible Z → Meets u H Z → Improves u X Z S →
        (∑ j, (Y j).ncard) + k + 1 < (∑ j, (Z j).ncard) + r + b₀ i := by
  obtain ⟨Y,y,m,v,_,l⟩ := x.less d hu e
  have := Domain.total y
  refine ⟨Y,y,m,v,by omega,fun Z z p h ↦ ?_⟩
  have := x.limit Z z p h
  have := Domain.total z
  omega

end FairMany.Ceiling
