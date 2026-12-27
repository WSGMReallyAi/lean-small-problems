module

public import LeanSmallProblems.FairFaceChoice

/-! A KKM argument on a specified face. Inactive people retain their
fixed utility floors in every optimization and every comparison. -/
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
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

open Classical in
noncomputable def mask (S : Set I) (y : S → ℝ) (i : I) : ℝ :=
  if h : i ∈ S then y ⟨i,h⟩ else 0

lemma mask_in {y : S → ℝ} (i : S) : mask S y i = y i := by simp [mask,i.property]

lemma mask_out {y : S → ℝ} (i) (e : i ∉ S) : mask S y i = 0 := by simp [mask,e]

lemma mask_sub {y : S → ℝ} : Active (mask S y) ⊆ S := by
  intro i h
  by_contra a
  exact (show 0 < mask S y i from h).ne' (mask_out i a)

lemma mask_nonneg {y : S → ℝ} (p : ∀ i, 0 ≤ y i) (i) : 0 ≤ mask S y i := by
  by_cases h : i ∈ S
  · rw [show mask S y i = _ from mask_in (y := y) ⟨i,h⟩]
    exact p _
  rw [mask_out i h]

lemma mask_continuous (S : Set I) : Continuous (mask S) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ S
  · exact (continuous_apply (A := fun _ ↦ ℝ) (⟨i,h⟩ : S)).congr
      (fun x ↦ (mask_in (y := x) ⟨i,h⟩).symm)
  exact continuous_const.congr (fun _ ↦ (mask_out i h).symm)

variable [Fintype I] [Finite G]

theorem projected (d : ScaleDown u p) (hu : ∀ i, StrictMono (u i))
    (a : attainable u H) (l : Labels u P H S) (b : S.Nonempty) :
    ∃ (w : I → ℝ) (V : S → I → Set G), (∀ i, 0 ≤ w i) ∧
      (Active w).Nonempty ∧ Active w ⊆ S ∧
      ∀ i : S, Panel u H (Active w) (V i) ∧ P (V i) i ∧ Opt u p H w (V i) := by
  classical
  let : Nonempty S := b.to_subtype
  let : Nonempty I := ⟨b.choose⟩
  let C (i : S) := {y : S → ℝ | Roof y ∧
    ∃ X : {X | Partitioned X ∧ Efficient u X ∧ Meets u H X ∧ P X i},
       Opt u p H (mask S y) X.val}
  have h (i) : IsClosed (C i) := by
    unfold C
    rw [ofPred_and]
    refine roof_closed.inter ?_
    refine some_closed fun X ↦ ?_
    exact (Opt.closed u p H X.val).preimage (mask_continuous S)
  have yes {y : S → ℝ} (z : Roof y) : (Active (mask S y)).Nonempty := by
    obtain ⟨i,q⟩ := Roof_positive z
    exact ⟨i,show 0 < mask S y i by rwa [mask_in]⟩
  have o (y : S → ℝ) (z : Roof y) : ∃ i, y ∈ C i ∧ 0 < y i := by
    obtain ⟨X,e,m⟩ := chosen d (mask_nonneg (fun i ↦ (z.1 i).1)) hu a
    obtain ⟨i,r,q⟩ := l _ mask_sub (yes z) X e
    let j : S := ⟨i,mask_sub r⟩
    refine ⟨j,⟨z,⟨X,e.part,e.po,e.base,q⟩,m⟩,?_⟩
    rw [← mask_in (y := y) j]
    exact r
  obtain ⟨y,z,_,g⟩ := Scarf.common h (fun _ _ t ↦ t.1) o
  choose X e using fun i ↦ (show _ ∧ _ from g i).2
  have f := mask_nonneg (fun i ↦ (z.1 i).1)
  refine ⟨mask S y,fun i ↦ (X i).val,f,yes z,mask_sub,fun i ↦ ?_⟩
  obtain ⟨x,t,r,q⟩ := (X i).property
  exact ⟨(e i).panel d f x t r,q,e i⟩

end FairMany.Tariff
