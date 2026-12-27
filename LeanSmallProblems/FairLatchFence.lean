module

public import LeanSmallProblems.FairLatchSharp

/-! At a maximum reserve all freely assignable recipients avoid protected singletons. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


/-- Group S may be paid with any singleton. Other recipients have
the local (k+1)-set guarantee. -/
structure OpenGroup (u : I → Set G → R) (H : I → Set G) (k : ℕ)
    (S : Set I) : Prop where
  group : S.Nonempty
  live : ∀ j, u j ∅ < u j (H j)
  attain : attainable u H
  outside : ∀ j ∉ S, Enough u H j (k + 1)
  single : ∀ j ∈ S, ∀ a, u j (H j) ≤ u j {a}

/-- In every payment leaving k goods, none of the goods outside U
can be free. -/
structure Fence (u : I → Set G → R) (H : I → Set G) (k : ℕ) (S : Set I)
    (U : Set G) : Prop extends OpenGroup u H k S where
  bound : Space.Cap u H k
  keep : ∀ W, Feasible W → Meets u H W → k ≤ (Free W).ncard → Free W ⊆ U
  blocks : ∀ a ∈ U, ∀ j ∉ S, u j {a} < u j (H j)

lemma OpenGroup.one (h : OpenGroup u H k S) (g : i ∈ S) :
    Enough u H i 1 := by
  intro A e _
  obtain ⟨a,rfl⟩ := ncard_eq_one.mp e
  exact h.single i g a

lemma OpenGroup.terms (h : OpenGroup u H k S) : Terms u H k S (fun _ ↦ 1) :=
  ⟨h.group,fun i _ ↦ h.live i,h.outside,fun _ g ↦ (h.one g).change (by omega)⟩

def InStock (S : Set I) (U : Set G) (X : I → Set G) :=
  ∀ i ∈ S, (X i).ncard = 1 ∧ X i ⊆ U

variable [Finite G]

theorem Fence.small (h : Fence u H k S U) (p : 0 < k) (w : Feasible W)
    (m : Meets u H W) (e : k ≤ (Free W).ncard) : InStock S U W := by
  intro i g
  have x := (h.terms.inside i g).cheap h.bound (by simp [add_comm]) w m e
  have l : (W i).ncard = 1 := x.antisymm (Axis.size_pos h.live m i)
  refine ⟨l,?_⟩
  obtain ⟨a,t⟩ := (ncard_pos (by toFinite_tac)).mp (p.trans_le e)
  obtain ⟨Y,y,c,_,_,v,s⟩ := Space.put w
    ((singleton_subset_iff.mpr t).trans subset_union_right)
    (fun j _ ↦ m j) (h.single _ g a)
  rw [ncard_singleton,l] at s
  apply Subset.trans _ (h.keep Y y c (by omega))
  exact fun z b ↦ v ⟨Or.inl b,fun u' ↦ t i (mem_singleton_iff.mp u' ▸ b)⟩

variable [Finite I]

theorem OpenGroup.room (h : OpenGroup u H k S) (hu : ∀ i, StrictMono (u i))
    (p : 0 < k) (n : ¬ Solution u k) : Space.Room u H k := by
  obtain ⟨X,x,m⟩ := h.attain
  exact h.terms.room hu p n x m (fun i _ ↦ (h.live i).trans_le (m i)) (by intros; omega)

end FairMany.Ceiling
