module

public import LeanSmallProblems.FairReserveRange

/-! The obstruction needs only the comparisons along a specified
perfect matching. All other comparisons may be omitted. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {I G A : Type*} [Finite G] [Nonempty I] {D : I → Pair G}

theorem Family.obstruction [Finite I] (d : Family D) :
    ¬ Passes (Partners fun i ↦ (D i).allow) := by
  let F j i := (D j).W (!i)
  have marks (j) : (D j).Marks (F j) := by
    intro i
    have h := (d.safe j).wing (!i) ∅ ((d.safe j).empty _)
    exact ⟨Set.ne_empty_iff_nonempty.mp (fun e ↦ h e.subset),Subset.rfl⟩
  intro yes
  obtain ⟨X,p,po,f⟩ := yes.solve (u := value (grades D F))
    (fun i ↦ strict ((D i.1).grade_mono (F i.1) i.2))
  exact d.reserve_fails marks p po f

variable [Fintype I] {K : I → Bool → ℕ}

theorem impossible (size : minimum K < Nat.card G) :
    ¬ Passes (G := G) (Partners fun j i E ↦ E.ncard ≤ K j i) := by
  obtain ⟨B,_,_,d⟩ := minimum_iff.mpr size
  have eq : (fun j ↦ (B j).allow) = (fun j i E ↦ E.ncard ≤ K j i) := by
    funext j i E; exact propext (d.rule j i E)
  rw [← eq]
  exact d.toFamily.obstruction

/-- A budget is attached to each target and is tested only by the partner. -/
def Paired (e : I × Bool ≃ A) (K : I → Bool → ℕ) (u : A → Set G → ℕ) (X : A → Set G) :=
  ∀ j i, ∃ E ⊆ X (e (j,i)), E.ncard ≤ K j i ∧
    u (e (j,!i)) (X (e (j,i)) \ E) ≤ u (e (j,!i)) (X (e (j,!i)))

theorem matching (e : I × Bool ≃ A) (size : minimum K < Nat.card G) :
    ∃ u : A → Set G → ℕ, (∀ a, StrictMono (u a)) ∧
      (∀ a, u a ∅ = 0) ∧ (∀ a, FairDivision.DR (u a)) ∧
      ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ Paired e K u X := by
  have h := impossible size
  rw [cover_iff_dr] at h
  simp only [not_forall,exists_prop] at h
  obtain ⟨u,m,z,r,no⟩ := h
  refine ⟨fun a ↦ u (e.symm a),fun _ ↦ m _,fun _ ↦ z _,fun _ ↦ r _,?_⟩
  rintro ⟨X,p,po,f⟩
  let Y := X ∘ e
  have q : Partitioned Y := by
    refine ⟨fun _ _ _ v w ↦ e.injective (p.1 v w),?_⟩
    intro x
    obtain ⟨j,t⟩ := p.2 x
    exact ⟨e.symm j,by simpa [Y] using t⟩
  apply no
  refine ⟨Y,q,?_,?_⟩
  · intro Z b w i
    have l := po (Z ∘ e.symm) (fun _ _ _ t s ↦ e.symm.injective (b t s))
      (fun a ↦ by simpa [Y] using w (e.symm a)) (e i)
    simpa [Y] using l
  intro j i
  obtain ⟨E,_,c,t⟩ := f j i
  exact ⟨E,c,by simpa [Y,contours] using t⟩

/-- With a directed budget matrix, any pairing can supply the upper bound. -/
theorem matrix (e : I × Bool ≃ A) (B : A → A → ℕ)
    (size : minimum (fun j i ↦ B (e (j, !i)) (e (j, i))) < Nat.card G) :
    ∃ u : A → Set G → ℕ, (∀ a, StrictMono (u a)) ∧
      (∀ a, u a ∅ = 0) ∧ (∀ a, FairDivision.DR (u a)) ∧
      ¬ ∃ X, Partitioned X ∧ Efficient u X ∧
        ∀ a b, ∃ E ⊆ X b, E.ncard ≤ B a b ∧ u a (X b \ E) ≤ u a (X a) := by
  obtain ⟨u,m,z,r,no⟩ := matching e size
  refine ⟨u,m,z,r,?_⟩
  rintro ⟨X,p,po,f⟩
  exact no ⟨X,p,po,fun j i ↦ f _ _⟩

end FairMany.Reserve
