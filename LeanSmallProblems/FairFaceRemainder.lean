module

public import LeanSmallProblems.FairFaceCross

/-! Subtract a cover for the inactive agents. Every surviving
minimum-size residual bundle then has a prescribed strict recipient. -/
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

variable [Finite G]

theorem Covers.two (c : Covers u H {i,j}ᶜ A) (x : Feasible X) (g : Meets u H X)
    [Finite I] (n : i ≠ j) :
    Nat.card I + (X i ∩ A).ncard + (X j ∩ A).ncard ≤ A.ncard + 2 := by
  let T : Set I := {i,j}ᶜ
  have e := c.count x g (Subset.rfl (s := T))
  have b : Items X T ∩ A ∪ (X i ∩ A ∪ X j ∩ A) ⊆ A :=
    union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
  have f : Disjoint (X i ∩ A) (X j ∩ A) :=
    disjoint_left.mpr fun _ a d ↦ n (x a.1 d.1)
  have d : Disjoint (Items X T ∩ A) (X i ∩ A ∪ X j ∩ A) := by
    apply disjoint_left.mpr
    rintro z ⟨⟨l,t,h⟩,_⟩ (w|w)
    · exact t (Or.inl (x h w.1))
    exact t (Or.inr (x h w.1))
  have r := ncard_le_ncard b
  rw [ncard_union_eq d,ncard_union_eq f] at r
  have p := ncard_add_ncard_compl ({i,j} : Set I)
  rw [ncard_pair n] at p
  unfold T at *
  omega

variable [Fintype I]

lemma Face.overlap_lt (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (d : Covers u H {i,j}ᶜ A) (z : (V i i).ncard = K i + s)
    (l : s < (V j j).ncard) :
    ((V i i \ A) ∩ (V j j \ A)).ncard < s := by
  by_contra! r
  obtain ⟨B,b,h⟩ := exists_subset_card_eq r
  have a := c.wants hu d z (b.trans inter_subset_left) h
  obtain ⟨_,_,p⟩ := c.lock j
  have m : B ⊂ V j j :=
    ⟨(b.trans inter_subset_right).trans sdiff_subset,fun t ↦ by
      have := ncard_le_ncard t
      omega⟩
  exact a.not_ge ((p.restrict hu m).1.trans (c.rows.low i j))

theorem Face.overlap (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (d : Covers u H {i,j}ᶜ A) (p : 0 < K i) (q : 0 < K j)
    (z : (V i i).ncard = K i + s) (e : (V j j).ncard = K j + t) :
    ((V i i \ A) ∩ (V j j \ A)).ncard < min s t := by
  rcases le_total s t with h|h
  · rw [min_eq_left h]
    exact c.overlap_lt hu d z (by omega)
  rw [min_eq_right h,inter_comm]
  exact c.symm.overlap_lt hu (by rwa [pair_comm]) e (by omega)

lemma Face.inter_payment (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (d : Covers u H {i,j}ᶜ A)
    (z : (V i i).ncard = K i + s) (e : (V j j).ncard = K j + t)
    (a : s ≤ (V i i \ A).ncard) :
    (V i j ∩ (V j j \ A)).ncard < t := by
  by_contra! r
  obtain ⟨B,b,h⟩ := exists_subset_card_eq r
  obtain ⟨C,l,f⟩ := exists_subset_card_eq a
  have y := c.wants hu d z l f
  have x := c.symm.wants hu (by rwa [pair_comm]) e (b.trans inter_subset_right) h
  exact c.block n ((b.trans inter_subset_left).trans subset_union_right)
    ((l.trans sdiff_subset).trans subset_union_left)
    (disjoint_left.mpr fun _ v w ↦ n ((c.rows.panels i).part.1 (l w).1 (b v).1))
    ((c.rows.low j i).trans_lt x) y

theorem Face.escapes (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (d : Covers u H {i,j}ᶜ A) (q : 0 < K j)
    (z : (V i i).ncard = K i + s) (e : (V j j).ncard = K j + t)
    (a : s ≤ (V i i \ A).ncard) : ¬ V i j ⊆ V j j \ A := by
  intro r
  have h := c.inter_payment hu n d z e a
  rw [inter_eq_self_of_subset_left r] at h
  obtain ⟨B,b,f,l⟩ := exists_subsuperset_card_eq (r.trans sdiff_subset)
    h.le (show t ≤ (V j j).ncard by omega)
  have m : V i j ⊂ B := ⟨b,fun g ↦ by have := ncard_le_ncard g; omega⟩
  have o : B ⊂ V j j := ⟨f,fun g ↦ by have := ncard_le_ncard g; omega⟩
  obtain ⟨_,_,p⟩ := c.lock j
  exact ((c.rows.low i j).trans_lt (hu j m)).not_ge (p.restrict hu o).1

end FairMany.Tariff
