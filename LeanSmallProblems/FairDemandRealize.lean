module

public import LeanSmallProblems.FairDemandFixed
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma

/-! With adjustable supplies the local constraints reduce exactly to
monotonicity, subadditivity and the owner's zero. -/
@[expose] public section
namespace FairMany.Deletion
open Set
variable {I G : Type} {p : Table I}

lemma Row.union_le {j : I} {f : Set I → ℕ} (r : Row j f)
    {A : Type} [Fintype A] (S : A → Set I) : f (⋃ i, S i) ≤ ∑ i, f (S i) := by
  classical
  suffices h : ∀ s : Finset A, f (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, f (S i) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [r.own] using r.mono (empty_subset ({j} : Set I))
  | @insert i s a ih =>
    rw [Finset.sum_insert a]
    simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left]
    exact (r.add _ _).trans (Nat.add_le_add_left ih _)

lemma disjoint_cost [Finite I] [Finite G] {K : Masks I G}
    (v : Valid p) (size : ∀ j S, (K j S).ncard = p j S)
    (dis : ∀ j, Feasible (K j)) (j : I) (D : Set G) :
    p j (covered K j D) ≤ D.ncard := by
  classical
  let L := {S | K j S ⊆ D}
  let := Fintype.ofFinite L
  have s : covered K j D ⊆ ⋃ T : L, T.val := by
    rintro i ⟨S,a,b⟩
    exact mem_iUnion.mpr ⟨⟨S,b⟩,a⟩
  have d : Feasible (fun T : L ↦ K j T.val) := fun _ _ _ a b ↦ Subtype.ext (dis j a b)
  refine ((v.rows j).mono s).trans (((v.rows j).union_le _).trans ?_)
  simp_rw [← size]
  rw [d.sum_sizes]
  exact ncard_le_ncard (iUnion_subset fun T ↦ T.property)

abbrev Stock (p : Table I) := Σ j : I, Option (Σ S : Set I, Fin (p j S))

def bundle (p : Table I) (j : I) : Set (Stock p) := {x | x.1 = j}

def chunk (p : Table I) (j : I) (S : Set I) : Set (Stock p) :=
  range fun a : Fin (p j S) ↦ (⟨j,some ⟨S,a⟩⟩ : Stock p)

lemma partition (p : Table I) : Partitioned (bundle p) :=
  ⟨fun _ _ _ a b ↦ Eq.trans (Eq.symm a) b,fun x ↦ ⟨x.1,rfl⟩⟩

instance stock_finite [Finite I] (p : Table I) : Finite (Stock p) := by
  classical
  let := Fintype.ofFinite I
  exact (inferInstance : Fintype (Stock p)).finite

lemma chunk_fits [Finite I] (v : Valid p) : Fits p (bundle p) (chunk p) := by
  have size (j S) : (chunk p j S).ncard = p j S := by
    unfold chunk
    rw [ncard_range_of_injective,Nat.card_fin]
    intro a b; simp
  have dis (j) : Feasible (chunk p j) := by
    rintro S T _ ⟨a,rfl⟩ ⟨b,e⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, Option.some.injEq, true_and] at e
    exact e.1.symm
  refine ⟨?_,size,fun j D _ ↦ disjoint_cost v size dis j D,?_⟩
  · rintro j S _ ⟨a,rfl⟩; rfl
  intro i e
  have a : (⟨i,none⟩ : Stock p) ∈ bundle p i := rfl
  rw [e] at a
  exact False.elim a

def Possible (p : Table I) :=
  ∃ G : Type, Finite G ∧ ∃ X : I → Set G, Partitioned X ∧ Realizes p X

theorem possible_iff [Finite I] : Possible p ↔ Valid p := by
  constructor
  · rintro ⟨G,f,X,x,r⟩
    exact ((fixed_iff x).mp r).1
  intro v
  exact ⟨Stock p,inferInstance,bundle p,partition p,
    (chunk_fits v).realize v (partition p)⟩

end FairMany.Deletion
