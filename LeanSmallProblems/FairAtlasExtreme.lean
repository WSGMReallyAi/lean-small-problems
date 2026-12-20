module

public import LeanSmallProblems.FairAtlasLocal

/-! All possible strict comparisons of one observer are jointly attainable,
while everyone else's strict comparisons are simultaneously minimized. -/
@[expose] public section
namespace FairMany.Atlas
open Set Deletion

variable {I G : Type} {P : Set (Plan I G)} {w : Ranks I G} {E : Requests I G}

def Model (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G)
    (u : I → Set G → ℕ) := Exact P w u ∧ Respects P E u

def possible (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G) (j : I) :
    Requests I G := fun X i A ↦ i = j ∧
      ∃ u, Model P w E u ∧ u i (X i) < u i A

variable [Finite I] [Finite G] [Nonempty I]

theorem Complete.combine (h : Complete P w E) (j : I) :
    Complete P w (add E (possible P w E j)) := by
  apply (local_iff h).mpr
  intro S o D _ t
  by_cases s : j ∈ S
  · obtain ⟨u,⟨m,e⟩,a⟩ := (t j s).2.2
    apply m.complete
    rintro X x i A (b|⟨y,rfl,rfl⟩)
    · exact e _ x _ _ b
    rwa [(t i y).2.1]
  apply h.weaken
  rintro X x i A (b|⟨y,_⟩)
  · exact b
  exact False.elim (s ((t i y).2.1 ▸ y))

theorem extreme (h : Complete P w E) (j : I) :
    ∃ v, Model P w E v ∧ (∀ i, v i ∅ = 0) ∧ (∀ i, FairDivision.DR (v i)) ∧
      ∀ u, Model P w E u → ∀ X ∈ P, ∀ A,
        (u j (X j) < u j A → v j (X j) < v j A) ∧
        ∀ i ≠ j, v i (X i) < v i A → u i (X i) < u i A := by
  obtain ⟨v,m,z,d,r⟩ := (h.combine j).realize
  refine ⟨v,⟨m,fun X x i A a ↦ (r X x i A).mpr (assigned x (.inl a))⟩,z,d,?_⟩
  rintro u ⟨b,c⟩ X x A
  refine ⟨fun a ↦ (r X x j A).mpr (assigned x (.inr ⟨rfl,u,⟨b,c⟩,a⟩)),?_⟩
  intro i n l
  obtain ⟨Y,y,e,B,s,t⟩ := (r X x i A).mp l
  exact b.forced c x ⟨Y,y,e,B,s,Or.imp_left (fun f ↦ f.resolve_right fun q ↦ n q.1) t⟩

theorem budget_extreme (h : Complete P w E) (j : I) :
    ∃ v, Model P w E v ∧ (∀ i, v i ∅ = 0) ∧ (∀ i, FairDivision.DR (v i)) ∧
      ∀ u, Model P w E u → ∀ X ∈ P, ∀ p q, Records p v X → Records q u X →
        ∀ l, q l {j} ≤ p l {j} ∧ ∀ S, j ∉ S → p l S ≤ q l S := by
  obtain ⟨v,m,z,d,r⟩ := extreme h j
  refine ⟨v,m,z,d,fun u a X x p q b c l ↦ ⟨?_,?_⟩⟩
  · obtain ⟨D,s,t,f⟩ := (b l {j} _).mpr le_rfl
    refine (c l {j} _).mp ⟨D,s,t,?_⟩
    rintro _ rfl
    exact le_of_not_gt fun e ↦ ((r u a X x _).1 e).not_ge (f _ rfl)
  intro S n
  obtain ⟨D,s,t,f⟩ := (c l S _).mpr le_rfl
  exact (b l S _).mp ⟨D,s,t,fun i w ↦ le_of_not_gt fun e ↦
    ((r u a X x _).2 i (fun eq ↦ n (eq ▸ w)) e).not_ge (f i w)⟩

end FairMany.Atlas
