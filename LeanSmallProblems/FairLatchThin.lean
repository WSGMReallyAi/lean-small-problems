module

public import LeanSmallProblems.FairLatchFence

/-! The full failing priority package and all other priority singletons lie in the permitted set. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}

variable [Finite G]

theorem Fence.trim (h : Fence u H k S U) (p : 0 < k)
    (x : Feasible X) (m : Meets u H X)
    (e : i ∈ S) (v : (X i).ncard = k + 1) (g : a ∈ X i) :
    ∃ Y, Feasible Y ∧ Meets u H Y ∧ Y i = {a} ∧ (∀ j, j ≠ i → Y j = X j) ∧
      X i \ {a} ⊆ Free Y ∧ InStock S U Y := by
  obtain ⟨Y,y,c,b,o,t,d⟩ := Space.put x
    ((singleton_subset_iff.mpr g).trans subset_union_left)
    (fun j _ ↦ m j) (h.single _ e a)
  rw [v,ncard_singleton] at d
  exact ⟨Y,y,c,b,o,(sdiff_subset_sdiff_left subset_union_left).trans t,
    h.small p y c (by omega)⟩

theorem Fence.block (h : Fence u H k S U) (p : 0 < k)
    (x : Feasible X) (m : Meets u H X)
    (e : i ∈ S) (v : (X i).ncard = k + 1) :
    X i ⊆ U ∧ ∀ j ∈ S, j ≠ i → (X j).ncard = 1 ∧ X j ⊆ U := by
  constructor
  · intro a g
    obtain ⟨Y,_,_,l,_,_,b⟩ := h.trim p x m e v g
    exact (b i e).2 (by rw [l]; exact rfl)
  obtain ⟨a,t⟩ := (ncard_pos (by toFinite_tac)).mp
    (show 0 < (X i).ncard by omega)
  obtain ⟨Y,_,_,_,o,_,b⟩ := h.trim p x m e v t
  exact fun j s n ↦ by rw [← o j n]; exact b j s

theorem Fence.two (h : Fence u H k S U) (m : Meets u H X)
    (s : j ∉ S) (g : a ∈ X j) (t : a ∈ U) :
    2 ≤ (X j).ncard := by
  have := Axis.size_pos h.live m j
  by_contra! n
  obtain ⟨z,w⟩ := ncard_eq_one.mp (show (X j).ncard = 1 by omega)
  have e : X j = {a} := by simp [w,show a = z by simpa [w] using g]
  exact (h.blocks a t j s).not_ge (by rw [← e]; exact m j)

/-- Maximality on S with one permitted good per member.
The other recipients are paid, with no restriction on their sizes. -/
structure Seat (u : I → Set G → R) (H : I → Set G)
    (S : Set I) (U : Set G) (Z : I → Set G) : Prop where
  feasible : Feasible Z
  paid : Meets u H Z
  single : InStock S U Z
  best : ∀ W, Feasible W → Meets u H W → InStock S U W →
    (∀ i ∈ S, u i (Z i) ≤ u i (W i)) → ∀ i ∈ S, u i (W i) ≤ u i (Z i)

variable [Finite I]

theorem Fence.seat (h : Fence u H k S U) (hu : ∀ i, StrictMono (u i))
    (p : 0 < k) (n : ¬ Solution u k) : ∃ Z, Seat u H S U Z := by
  obtain ⟨W,w,m,v⟩ := h.room hu p n
  obtain ⟨Z,⟨z,c,j⟩,b⟩ := Set.Finite.exists_maximalFor
    (fun W : I → Set G ↦ fun i : S ↦ u i.val (W i.val))
    {Z | Feasible Z ∧ Meets u H Z ∧ InStock S U Z} (by toFinite_tac)
    ⟨W,w,m,h.small p w m v⟩
  exact ⟨Z,z,c,j,fun Y y g e t i a ↦ b (j := Y) ⟨y,g,e⟩
    (fun j ↦ t _ j.property) ⟨i,a⟩⟩

end FairMany.Ceiling
