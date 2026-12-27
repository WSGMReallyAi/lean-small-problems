module

public import LeanSmallProblems.FairLatchGuard

/-! Equality in the k-good reserve forces a movable singleton outside the group. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


variable [Finite I] [Finite G]

theorem OpenGroup.escape (h : OpenGroup u H k S) (hu : ∀ i, StrictMono (u i))
    (p : 0 < k) (n : ¬ Solution u k) (l : Space.Cap u H k) :
    ∃ W, Feasible W ∧ Meets u H W ∧ (Free W).ncard = k ∧
      ∃ q ∉ S, ¬ Short u H q ∧ (W q).ncard = 1 ∧
        ∃ a ∈ Free W, u q (H q) ≤ u q {a} := by
  let U := {a : G | ∀ j ∉ S, u j {a} < u j (H j)}
  by_contra g
  apply n
  suffices keep : ∀ W, Feasible W → Meets u H W → k ≤ (Free W).ncard → Free W ⊆ U from
    Fence.solve ⟨h,l,keep,fun _ v ↦ v⟩ hu p
  intro W w m s a f q e
  apply lt_of_not_ge
  intro b
  have t : ¬ Short u H q := fun c ↦ (l.excludes h.live w m s f c).not_ge b
  obtain ⟨Y,y,z,_,_,_,v⟩ := Space.put w
    ((singleton_subset_iff.mpr f).trans subset_union_right) (fun j _ ↦ m j) b
  rw [ncard_singleton] at v
  have := l Y y z
  have := Axis.size_pos h.live m q
  exact g ⟨W,w,m,(l W w m).antisymm s,q,e,t,by omega,a,f,b⟩

theorem OpenGroup.more (h : OpenGroup u H k S) (hu : ∀ i, StrictMono (u i))
    (p : 0 < k) (n : ¬ Solution u k) (s : ∀ q ∉ S, Short u H q) :
    Space.Room u H (k + 1) := by
  by_contra bad
  have l : Space.Cap u H k := fun W w m ↦ Nat.le_of_not_lt fun b ↦ bad ⟨W,w,m,b⟩
  obtain ⟨_,_,_,_,q,e,t,_⟩ := h.escape hu p n l
  exact t (s q e)

theorem OpenGroup.solve (h : OpenGroup u H k S) (hu : ∀ i, StrictMono (u i))
    (p : 0 < k) (l : Space.Cap u H k) (s : ∀ q ∉ S, Short u H q) :
    Solution u k := by
  by_contra bad
  obtain ⟨W,w,m,t⟩ := h.more hu p bad s
  exact Nat.not_succ_le_self _ (t.trans (l W w m))

end FairMany.Ceiling
