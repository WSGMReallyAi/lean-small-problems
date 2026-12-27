module

public import LeanSmallProblems.FairFaceRemainder

/-! If both rows use their entire allowance of covered goods
on their failed owners and only one other good remains, both
off-diagonal packages contain that very same good. -/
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

variable {C : Set G}
variable [Fintype I] [Finite G]

lemma Face.extra (c : Face u K H {i,j} F V v) (n : i ≠ j)
    (a : (V i j ∩ A).ncard = 0) :
    V i j \ (V j j \ A) ⊆ Aᶜ \ ((V i i \ A) ∪ (V j j \ A)) := by
  rintro x ⟨b,d⟩
  refine ⟨fun e ↦ ?_,fun h ↦ h.elim (fun r ↦ n ((c.rows.panels i).part.1 r.1 b)) d⟩
  exact a.not_gt ((ncard_pos (toFinite _)).mpr ⟨x,b,e⟩)

lemma Face.outside (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (d : Covers u H {i,j}ᶜ A) (q : 0 < K j)
    (z : (V i i).ncard = K i + s) (e : (V j j).ncard = K j + t)
    (a : s ≤ (V i i \ A).ncard) :
    1 ≤ (V i j ∩ A).ncard + (Aᶜ \ ((V i i \ A) ∪ (V j j \ A))).ncard := by
  by_contra! o
  obtain ⟨x,l,g⟩ := Set.not_subset.mp (c.escapes hu n d q z e a)
  have p := c.extra n (A := A) (by omega) (show x ∈ V i j \ (V j j \ A) from ⟨l,g⟩)
  have := (ncard_pos (toFinite _)).mpr (Set.nonempty_of_mem p)
  omega

theorem Face.exhaust (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (d : Covers u H {i,j}ᶜ A)
    (z : (V i i).ncard = K i + s)
    (a : s ≤ ((V i i \ A) \ V j i).ncard)
    (l : V j i ⊆ (V i i \ A) ∪ V i j) :
    (V i i ∩ A).ncard = 0 ∧ ((V i i \ A) \ V j i).ncard ≤ s := by
  obtain ⟨B,b,f⟩ := exists_subset_card_eq a
  have p := b.trans sdiff_subset
  have z : V i i ⊆ V j i ∪ B := by
    intro x m
    by_contra h
    have t : x ∉ V j i := fun r ↦ h (Or.inl r)
    exact c.leave hu n (l.trans (union_subset_union sdiff_subset Subset.rfl))
      ((p.trans sdiff_subset).trans subset_union_left)
      (disjoint_left.mpr fun _ e g ↦ (b g).2 e) (c.rows.low j i) (c.wants hu d z p f)
      (Or.inl m) t (fun r ↦ h (Or.inr r))
  refine ⟨?_,(ncard_le_ncard (show (V i i \ A) \ V j i ⊆ B from fun _ m ↦
    (z m.1.1).resolve_left m.2)).trans f.le⟩
  by_contra! o
  obtain ⟨x,m,h⟩ := (ncard_pos (toFinite _)).mp (Nat.pos_of_ne_zero o)
  exact (z m).elim (fun r ↦ (l r).elim (fun t ↦ t.2 h) (fun t ↦ n ((c.rows.panels i).part.1 m t)))
    (fun r ↦ (p r).2 h)

theorem Face.same_good (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (d : Covers u H {i,j}ᶜ A) (q : 0 < K j)
    (z : (V i i).ncard = K i + s) (e : (V j j).ncard = K j + t)
    (a : s ≤ (V i i \ A).ncard) (b : t ≤ (V j j \ A).ncard)
    (f : (V i j ∩ A).ncard = 0) (g : (V j i ∩ A).ncard = 0)
    (l : (Aᶜ \ ((V i i \ A) ∪ (V j j \ A))).ncard ≤ 1) :
    (V i i \ A).ncard + 1 < 2 * s ∨ K i < s := by
  have r := c.symm.inter_payment hu n.symm (by rwa [pair_comm]) e z b
  rw [inter_comm] at r
  have := ncard_inter_add_ncard_sdiff_eq_ncard (V i i \ A) (V j i)
  by_contra! o
  suffices m : V j i ⊆ (V i i \ A) ∪ V i j by
    have h := c.exhaust hu n d z (by omega) m
    have := ncard_inter_add_ncard_sdiff_eq_ncard (V i i) A
    omega
  obtain ⟨x,h,y⟩ := Set.not_subset.mp (c.escapes hu n d q z e a)
  have w := c.extra n f (show x ∈ V i j \ (V j j \ A) from ⟨h,y⟩)
  intro t v
  by_cases u : t ∈ V i i \ A
  · exact Or.inl u
  have k := c.symm.extra n.symm g (show t ∈ V j i \ (V i i \ A) from ⟨v,u⟩)
  rw [union_comm] at k
  exact Or.inr (((ncard_le_one (toFinite _)).mp l x w t k) ▸ h)

end FairMany.Tariff
