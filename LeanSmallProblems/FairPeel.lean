module

public import LeanSmallProblems.FairFavorites

/-! Repeated elimination using only singleton rankings, without a given
matching. In a counterexample all singleton positions survive every pass. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R C : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {W : I → Set G} {k d : ℕ} {P : Set G}

/-- The weak upper contour of x fits inside P and has fewer than n items. -/
def contender (u : I → Set G → R) (P : Set G) (i : I) (x : G) : Prop :=
  let U := {y | u i {x} ≤ u i {y}}
  U ⊆ P ∧ U.ncard < Nat.card I

def prune (u : I → Set G → R) (P : Set G) : Set G :=
  {x | ∃ i l, i ≠ l ∧ contender u P i x ∧ contender u P l x}

def survivors (u : I → Set G → R) : ℕ → Set G
  | 0 => univ
  | t + 1 => prune u (survivors u t)

omit [Finite I] [Finite G] in
lemma prune_sub (u : I → Set G → R) (P : Set G) : prune u P ⊆ P := by
  rintro x ⟨_,_,_,a,_⟩
  exact a.1 (show _ ≤ _ from le_rfl)

omit [Finite I] in
theorem survivors_fixed (u : I → Set G → R) :
    prune u (survivors u (Nat.card G)) = survivors u (Nat.card G) := by
  have bound (t : ℕ) : prune u (survivors u t) = survivors u t ∨
      (survivors u t).ncard + t ≤ Nat.card G := by
    induction t with
    | zero => exact .inr (by simp [survivors])
    | succ t ih =>
      rw [survivors]
      rcases ih with eq|le
      · exact .inl (by rw [eq]; exact eq)
      by_cases e : prune u (survivors u t) = survivors u t
      · exact .inl (by rw [e]; exact e)
      have := ncard_lt_ncard (ssubset_of_subset_of_ne (prune_sub u _) e)
      exact .inr (by omega)
  rcases bound (Nat.card G) with eq|le
  · exact eq
  have e := (ncard_eq_zero (by toFinite_tac)).mp
    (show (survivors u (Nat.card G)).ncard = 0 by omega)
  rw [e]
  exact Subset.antisymm (prune_sub _ _) (empty_subset _)

namespace Growing
variable [Nonempty I]

lemma Accessible.contenders (ac : Accessible u W)
    (low : ∀ x ∉ Rigid W ∅, ∀ i, u i {x} < u i (W i))
    (sub : Rigid W ∅ ⊆ P) {i : I} {x : G} (e : u i (W i) ≤ u i {x}) :
    contender u P i x := by
  have ne : (Big W).Nonempty := by
    obtain ⟨l⟩ := (inferInstance : Nonempty I)
    by_contra h
    exact (show l ∉ (∅ : Set I) by simp)
      (ac ∅ (not_nonempty_iff_eq_empty.mp h).subset (by simp [SinglesClosed]) l)
  have ins : {y | u i {x} ≤ u i {y}} ⊆ Rigid W ∅ :=
    fun y a ↦ by_contradiction fun n ↦ (low _ n i).not_ge (e.trans a)
  have := rigid_size W ∅
  have := (ncard_pos (by toFinite_tac)).mpr ne
  exact ⟨ins.trans sub,(ncard_le_ncard ins).trans_lt (by omega)⟩

/-- Every assigned singleton needs a second admirer. Both upper contours
are confined to the assigned singletons, even in the presence of ties. -/
theorem Accessible.survive (ac : Accessible u W)
    (low : ∀ x ∉ Rigid W ∅, ∀ i, u i {x} < u i (W i)) (t : ℕ) :
    Rigid W ∅ ⊆ survivors u t := by
  induction t with
  | zero => exact subset_univ _
  | succ t ih =>
    rintro x ⟨l,a,m⟩
    have b : l ∉ Big W := fun h ↦ a (.inr h)
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr m)
      (by rw [ncard_singleton]; exact (not_not.mp b).le)
    have cut : ¬ SinglesClosed u W ({l} : Set I)ᶜ := by
      intro cl
      exact ac ({l} : Set I)ᶜ (fun ⦃i⦄ z e ↦ b ((show i = l from e) ▸ z)) cl
        l (mem_singleton _)
    unfold SinglesClosed at cut
    push Not at cut
    obtain ⟨i,h,q,_,v,z⟩ := cut
    have ql : q = l := not_not.mp z
    rw [ql,← eq] at v
    exact ⟨i,l,h,ac.contenders low ih v,ac.contenders low ih (by rw [eq])⟩

end Growing

variable [Nonempty I]

/-- Only the surviving contenders must agree on group membership outside H. -/
theorem peel_bound (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (t : ℕ)
    (color : I → C) (H : Set G) (many : H.ncard + d ≤ (range color).ncard)
    (edge : d ≤ k ∨ H.ncard + d < (range color).ncard)
    (share : ∀ i l x, x ∉ H → contender u (survivors u t) i x →
      contender u (survivors u t) l x → color i = color l) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases small : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨Y,h,a,po,z⟩ := extra_goods hk small hu
    exact ⟨Y,⟨h,a⟩,po,z⟩
  let b := Nat.card G - (Nat.card I + k)
  have e : Nat.card G = Nat.card I + k + b := by unfold b; omega
  obtain ⟨f,_,inj,_⟩ := pool_exists u (by omega)
  have g : Good u (fun i ↦ {f i}) := by
    refine ⟨?_,by simp,by simp [Big],by simp [Big]⟩
    intro i j x a c
    exact inj ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp c))
  obtain ⟨W,w,_⟩ := limited_above g (by decide : 2 ≤ 2) (by simp)
  by_contra no
  obtain ⟨few,ac,low⟩ := w.bound_roots hu e hk (by omega) no
  obtain ⟨p,hp,edges⟩ := crossing_goods w.alloc ac (Z := W) (fun _ ↦ le_rfl) color
  have sub := ac.survive low t
  have inc : range p ⊆ H := by
    rintro _ ⟨c,rfl⟩
    obtain ⟨i,l,a,b,_,z,q⟩ := edges c
    exact by_contradiction fun h ↦ a ((share _ _ _ h (ac.contenders low sub z)
      (ac.contenders low sub q)).trans b)
  have lim := ncard_le_ncard inc
  rw [ncard_range_of_injective hp,Nat.card_coe_set_eq] at lim
  have := ncard_sdiff_add_ncard_of_subset (image_subset_range color (Big W))
  have := ncard_image_le (s := Big W) (f := color)
  omega

/-- It is enough that the elimination process removes d goods' worth
of potential singleton positions from the population bound. -/
theorem peel_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (t : ℕ)
    (few : (survivors u (t + 1)).ncard + d ≤ Nat.card I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  peel_bound hu hk m t id (survivors u (t + 1)) (by simpa using few) (.inl dk)
    (fun i l x h a b ↦ by_contradiction fun n ↦ h ⟨i,l,n,a,b⟩)

end FairMany
