module

public import LeanSmallProblems.FairJointSharp

/-! Covering the Pareto utility vectors by failed tests. With all agents
as observers, each feasible test can cover at most one vector. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set
variable {I G R T : Type*} [LinearOrder R] {u : I → Set G → R}
  {X : T → I → Set G} {S : Set I}

def utility (u : I → Set G → R) (Y : I → Set G) (i : I) := u i (Y i)

def frontier (u : I → Set G → R) (L : (I → Set G) → Prop) : Set (I → R) :=
  utility u '' {Y | Partitioned Y ∧ Efficient u Y ∧ L Y}

def misses (O : T → Set I) (v : T → I → R) : Set (I → R) :=
  {w | ∃ t, ∀ i ∈ O t, w i ≤ v t i}

theorem cover_iff (O : T → Set I) (v : T → I → R) :
    raised S O u v ↔ ¬ frontier u (fun Y ↦ live Y = S) ⊆ misses O v := by
  constructor
  · rintro ⟨Y,x,p,l,a⟩ b
    obtain ⟨t,h⟩ := b ⟨Y,⟨x,p,l⟩,rfl⟩
    obtain ⟨i,d,e⟩ := a t
    exact e.not_ge (h i d)
  intro no
  obtain ⟨_,⟨Y,⟨x,p,l⟩,rfl⟩,h⟩ := not_subset.mp no
  refine ⟨Y,x,p,l,fun t ↦ ?_⟩
  by_contra! b
  exact h ⟨t,b⟩

/-- Equality is the only way a feasible start can prevent all strict gains. -/
lemma same {Y Z : I → Set G} (y : Efficient u Y) (z : Feasible Z) :
    (∀ i, u i (Y i) ≤ u i (Z i)) ↔ utility u Y = utility u Z := by
  constructor
  · exact fun a ↦ funext fun i ↦ le_antisymm (a i) (y Z z a i)
  exact fun a i ↦ (congrFun a i).le

theorem all_iff (x : ∀ t, Feasible (X t)) :
    raised S (fun _ ↦ univ) u (fun t ↦ utility u (X t)) ↔
      ¬ frontier u (fun Y ↦ live Y = S) ⊆ range (fun t ↦ utility u (X t)) := by
  rw [cover_iff]
  apply not_congr
  constructor
  · rintro a _ ⟨Y,⟨p,e,l⟩,rfl⟩
    obtain ⟨t,b⟩ := a (mem_image_of_mem _ (show Y ∈ {Y | Partitioned Y ∧ Efficient u Y ∧
      live Y = S} from ⟨p,e,l⟩))
    exact ⟨t,((same e (x t)).mp (fun i ↦ b i trivial)).symm⟩
  intro a v b
  obtain ⟨t,rfl⟩ := a b
  exact ⟨t,fun _ _ ↦ le_rfl⟩

/-- Works even when the indexing type of tests is infinite. -/
theorem obstruction_size [Finite I] [Finite G] (x : ∀ t, Feasible (X t))
    (bad : ¬ raised S (fun _ ↦ univ) u (fun t ↦ utility u (X t))) :
    (frontier u (fun Y ↦ live Y = S)).ncard ≤ (range (fun t ↦ utility u (X t))).ncard := by
  have f : (range (fun t ↦ utility u (X t))).Finite :=
    (finite_range (utility u)).subset fun _ ⟨t,h⟩ ↦ ⟨X t,h⟩
  exact ncard_le_ncard (not_not.mp (fun a ↦ bad ((all_iff x).mpr a))) f

/-- At least one point per possible peak holder, *on the same participation set*. -/
theorem peaks [Finite I] [Finite G] (m : ∀ i, StrictMono (u i))
    (room : S.ncard < Nat.card G) :
    S.ncard ≤ (frontier u (fun Y ↦ live Y = S)).ncard := by
  let F := frontier u (fun Y ↦ live Y = S)
  let H (v : I → R) := {j ∈ S | ∀ B, B.ncard + (S.ncard - 1) ≤ Nat.card G → u j B ≤ v j}
  have fin : F.Finite := (toFinite _).image _
  have sub : (fun i ↦ ({i} : Set I)) '' S ⊆ H '' F := by
    rintro _ ⟨i,b,rfl⟩
    obtain ⟨Y,y,e,l,q⟩ := peak m b room.le
    refine ⟨_,⟨Y,⟨y,e,l⟩,rfl⟩,?_⟩
    ext j
    refine ⟨fun z ↦ ?_,fun a ↦ by rw [mem_singleton_iff] at a; subst j; exact ⟨b,q⟩⟩
    change j = i
    by_contra n
    have r := rest_size m y.1 l b q z.1 n
    have a := peak_size m y.1 l z.1 z.2
    have p := (ncard_pos (toFinite S)).mpr (show S.Nonempty from ⟨i,b⟩)
    omega
  have w := (ncard_le_ncard sub (fin.image H)).trans (ncard_image_le fin)
  rwa [ncard_image_of_injective _ (by intro a b h; simpa using h)] at w

theorem few [Finite I] [Finite G] [Finite T] (m : ∀ i, StrictMono (u i))
    (room : S.ncard < Nat.card G) (small : Nat.card T < S.ncard)
    (x : ∀ t, Feasible (X t)) :
    raised S (fun _ ↦ univ) u (fun t ↦ utility u (X t)) := by
  by_contra bad
  have c := (peaks m room).trans (obstruction_size x bad)
  rw [← image_univ] at c
  exact small.not_ge ((c.trans (ncard_image_le (toFinite _))).trans_eq (ncard_univ _))

end FairMany.Atlas.Joint
