module

public import LeanSmallProblems.FairJointCover

/-! Eliminate Pareto optimality from the family of tests. Only origins
whose entire equal-utility class fails may enter a negative certificate. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {P : (I → Set G) → Prop} {D : Set (I → Set G)}

def hard (u : I → Set G → R) (P : (I → Set G) → Prop) :=
  {X | Partitioned X ∧ ∀ Z, Partitioned Z → utility u X = utility u Z → ¬ P Z}

def beats (u : I → Set G → R) (D : Set (I → Set G)) :=
  ∃ W, Feasible W ∧ ∀ X ∈ D, ∃ i, u i (X i) < u i (W i)

variable [Finite I] [Finite G] [Nonempty I]

theorem family (m : ∀ i, StrictMono (u i)) :
    (∃ Y, Partitioned Y ∧ Efficient u Y ∧ P Y) ↔ beats u (hard u P) := by
  constructor
  · rintro ⟨Y,y,e,p⟩
    refine ⟨Y,y.1,fun X x ↦ ?_⟩
    by_contra! n
    exact x.2 Y y ((same e x.1.1).mp n).symm p
  rintro ⟨W,w,b⟩
  obtain ⟨Y,y,c,e,h⟩ := extend m w
  by_contra! n
  have t : Y ∈ hard u P := by
    refine ⟨⟨y,c⟩,fun Z z a ↦ n Z z ?_⟩
    intro V v l i
    change u i (V i) ≤ utility u Z i
    rw [← a]
    apply e V v _ i
    intro j
    exact (congrFun a j).le.trans (l j)
  obtain ⟨i,r⟩ := b Y t
  exact r.not_ge (h i)

omit [Nonempty I] in
/-- Without restrictions on the number of tests, the minimal obstruction
uses exactly as many tests as there are Pareto utility vectors. -/
theorem family_size (valid : ∀ X ∈ D, Feasible X)
    (no : ¬ beats u D) :
    (vectors u).ncard ≤ D.ncard := by
  have sub : vectors u ⊆ utility u '' D := by
    rintro _ ⟨Y,⟨y,e⟩,rfl⟩
    by_contra n
    apply no
    refine ⟨Y,y.1,fun X x ↦ ?_⟩
    by_contra! c
    exact n ⟨X,x,((same e (valid X x)).mp c).symm⟩
  exact (ncard_le_ncard sub ((toFinite D).image _)).trans (ncard_image_le (toFinite _))

theorem exact_size (m : ∀ i, StrictMono (u i)) (h : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ P Y) :
    ∃ D ⊆ hard u P, ¬ beats u D ∧ D.ncard = (vectors u).ncard := by
  classical
  have pick (v : vectors u) : ∃ Y, (Partitioned Y ∧ Efficient u Y) ∧ utility u Y = v.val :=
    v.property
  choose Y a b using pick
  refine ⟨range Y,?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    refine ⟨(a v).1,fun Z z t p ↦ h ⟨Z,z,?_,p⟩⟩
    intro W w l i
    exact (((a v).2 W w (fun j ↦ (congrFun t j).le.trans (l j)) i).trans (congrFun t i).le)
  · rintro ⟨W,w,q⟩
    obtain ⟨Z,z,c,e,t⟩ := extend m w
    let v : vectors u := ⟨utility u Z,⟨Z,⟨⟨z,c⟩,e⟩,rfl⟩⟩
    obtain ⟨i,r⟩ := q (Y v) (mem_range_self _)
    exact r.not_ge ((t i).trans (congrFun (b v) i).ge)
  have inj : Function.Injective Y := fun v w p ↦
    Subtype.ext ((b v).symm.trans ((congrArg (utility u) p).trans (b w)))
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq]

theorem uniform {n m k : ℕ} (hn : 0 < n) :
    Universal n m k ↔ ∀ u : Fin n → Set (Fin m) → ℕ, (∀ i, StrictMono (u i)) →
      (∀ i A, u i A < 2 ^ m) → beats u (hard u (UniformEF k u)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  unfold Universal Guaranteed
  rw [cover_iff_bounded]
  simp only [Nat.card_fin]
  exact ⟨fun h u a c ↦ (family a).mp (h u a c),fun h u a c ↦ (family a).mpr (h u a c)⟩

end FairMany.Atlas.Joint
