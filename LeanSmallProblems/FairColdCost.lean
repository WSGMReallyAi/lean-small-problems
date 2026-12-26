module

public import LeanSmallProblems.FairSpaceMain
public import LeanSmallProblems.FairCeilingChain

/-! Omitting an agent saves exactly a full ceiling whenever they
can hold a large package. The resulting optimality statement only
uses the floors and does not impose efficiency. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def hot (u : I → Set G → R) (F : I → Set G) := neighborhood u F univ

def cold (u : I → Set G → R) (F : I → Set G) := (hot u F)ᶜ

def Omit (u : I → Set G → R) (F : I → Set G) (i : I) (X : I → Set G) :=
  Feasible X ∧ ∀ l, l ≠ i → u l (F l) ≤ u l (X l)

def pool (X : I → Set G) (i : I) := X i ∪ Free X

lemma cold_iff : a ∈ cold u F ↔ ∀ i, u i {a} < u i (F i) :=
  ⟨fun n i ↦ lt_of_not_ge fun d ↦ n ⟨i,mem_univ _,d⟩,by
    rintro t ⟨i,_,w⟩; exact (t i).not_ge w⟩

variable [Finite G]

theorem limit (l : Cap u F h) (c : Enough u F i b) (x : Omit u F i X) :
    (pool X i).ncard ≤ b + h := by
  by_contra! g
  obtain ⟨A,s,t⟩ := exists_subset_card_eq (show b ≤ (X i ∪ Free X).ncard from
    (Nat.le_add_right b h).trans g.le)
  obtain ⟨Y,y,e,w,_⟩ := Ceiling.put x.1 s
  have a : Available u F i A := by
    refine ⟨Y,y,e.ge,?_⟩
    intro j n; rw [w j n]; exact x.2 _ n
  obtain ⟨W,f,m,_,_,_,r⟩ := Space.put x.1 s x.2 (c _ t a)
  have := l W f m
  unfold pool at g
  rw [ncard_union_eq (vacant X i)] at g
  omega

theorem minimal (l : Cap u F h) (c : Enough u F i b) (x : Omit u F i X)
    (e : b + h ≤ (pool X i).ncard) (y : Omit u F i Y) :
    (⋃ j ∈ ({i} : Set I)ᶜ, X j).ncard ≤ (⋃ j ∈ ({i} : Set I)ᶜ, Y j).ncard := by
  have t (Z : I → Set G) (z : Feasible Z) :
      (⋃ j ∈ ({i} : Set I)ᶜ, Z j) = (pool Z i)ᶜ := by
    ext a
    simp only [mem_iUnion,mem_compl_iff,mem_singleton_iff,pool,mem_union,Free,mem_ofPred_eq]
    constructor
    · rintro ⟨j,n,g⟩ (t|t)
      · exact n (z g t)
      exact t j g
    intro d
    obtain ⟨j,g⟩ := not_forall_not.mp (show ¬ ∀ j, a ∉ Z j from fun q ↦ d (Or.inr q))
    exact ⟨j,fun w ↦ d (Or.inl (w ▸ g)),g⟩
  rw [t X x.1,t Y y.1]
  have := limit l c y
  have := ncard_add_ncard_compl (pool X i)
  have := ncard_add_ncard_compl (pool Y i)
  omega

theorem unavailable (l : Cap u F h) (x : Omit u F i X) (s : A ⊆ pool X i)
    (r : u i (F i) ≤ u i A) : (pool X i).ncard ≤ A.ncard + h := by
  obtain ⟨Y,y,m,_,_,_,d⟩ := Space.put x.1 s x.2 r
  have := l Y y m
  unfold pool
  rw [ncard_union_eq (vacant X i)]
  omega

variable [Finite I]

theorem cold_pool (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (g : ∀ j, Short u F j) (c : Enough u F i b) (x : Omit u F i X)
    (e : b + h ≤ (pool X i).ncard) (d : 0 < h) : pool X i ⊆ cold u F := by
  intro a w
  obtain ⟨B,s,t⟩ := exists_subset_card_eq (show b ≤ (pool X i \ {a}).ncard by
    rw [ncard_sdiff_singleton_of_mem w]; omega)
  have f := s.trans sdiff_subset
  obtain ⟨Y,y,r,o,_⟩ := Ceiling.put x.1 f
  have k : Available u F i B := ⟨Y,y,r.ge,fun j z ↦ by rw [o j z]; exact x.2 _ z⟩
  obtain ⟨W,y,m,_,_,p,z⟩ := Space.put x.1 f x.2 (c _ t k)
  have f' : a ∈ Free W := p ⟨w,fun b ↦ (s b).2 rfl⟩
  unfold pool at e
  rw [ncard_union_eq (vacant X i)] at e
  exact cold_iff.mpr fun j ↦ l.excludes v y m (by omega) f' (g j)

lemma cold_large (l : Cap u F 1) (b : Base u (fun _ ↦ k + 1) F)
    (g : ∀ j, Short u F j) (x : Large u F k i X) : X i ⊆ cold u F := by
  have d : X i ⊆ pool X i := subset_union_left
  have := ncard_le_ncard d
  have := x.size
  exact d.trans (cold_pool l b.pos g (b.cap i) ⟨x.part.1,fun j _ ↦ x.base j⟩
    (by omega) (by omega))

end FairMany.Cold
