module

public import LeanSmallProblems.FairAtlasPack

/-! An exact criterion for an entire Pareto frontier with prescribed rankings. -/
@[expose] public section
namespace FairMany.Atlas
open Set
variable {I G : Type} {P : Set (Plan I G)} {w : Ranks I G} {E : Requests I G}
  {X Y : Plan I G} {i : I} {A : Set G} {u : I → Set G → ℕ}

structure Complete (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G) : Prop where
  full : ∀ X ∈ P, Partitioned X
  maximal : ∀ X ∈ P, ∀ Y ∈ P, w X ≤ w Y → w Y ≤ w X
  ties : ∀ Y, Partitioned Y → ∀ X ∈ P, (∀ i, ∃ Z ∈ P, Y i = Z i ∧ w Z i = w X i) → Y ∈ P
  packs : Packs P w E

structure Exact (P : Set (Plan I G)) (w : Ranks I G) (u : I → Set G → ℕ) : Prop where
  strict : ∀ i, StrictMono (u i)
  frontier : ∀ X, X ∈ P ↔ Partitioned X ∧ Efficient u X
  order : ∀ X ∈ P, ∀ Y ∈ P, ∀ i, u i (X i) ≤ u i (Y i) ↔ w X i ≤ w Y i

def Respects (P : Set (Plan I G)) (E : Requests I G) (u : I → Set G → ℕ) :=
  ∀ X ∈ P, ∀ i A, E X i A → u i (X i) < u i A

variable [Finite I] [Finite G]

namespace Complete

lemma honest (h : Complete P w E) (x : X ∈ P) (j : I) :
    X j ∈ lower P w E X j := by
  obtain ⟨Y,y,d⟩ := h.packs.cover (h.full _ x).1
  have le : w X ≤ w Y := fun i ↦ le_of_not_gt fun a ↦ d i (higher y x a)
  exact fun n ↦ d j (Forced.mono n Subset.rfl (h.maximal X x Y y le j))

lemma ranks (h : Complete P w E) (x : X ∈ P) (y : Y ∈ P) (j : I) :
    X j ∈ lower P w E Y j ↔ w X j ≤ w Y j :=
  ⟨fun d ↦ le_of_not_gt fun a ↦ d (higher y x a),
   fun le n ↦ h.honest x j (Forced.mono n Subset.rfl le)⟩

lemma box (h : Complete P w E) : BoxCover P (lower P w E) := by
  have inc {U V : Plan I G} (j : I) (le : w U j ≤ w V j) :
      lower P w E U j ⊆ lower P w E V j :=
    fun _ n a ↦ n (Forced.mono a Subset.rfl le)
  refine ⟨h.full,fun _ _ _ _ _ s n a ↦ n (Forced.mono a s le_rfl),
    fun _ x ↦ h.honest x,?_,?_,?_,fun _ y ↦ h.packs.cover y.1⟩
  · intro X x j A n s
    exact by_contra fun d ↦ n (step x ⟨s,d⟩)
  · intro U _ V _ j
    exact (le_total (w U j) (w V j)).imp (inc j) (inc j)
  exact fun _ x _ y j d ↦ inc j ((h.ranks x y j).mp d)

theorem raw [Nonempty I] (h : Complete P w E) :
    Exact P w (BoxCover.score P (lower P w E)) := by
  let L := lower P w E
  have ord (X) (x : X ∈ P) (Y) (y : Y ∈ P) (j) :
      BoxCover.score P L j (X j) ≤ BoxCover.score P L j (Y j) ↔ w X j ≤ w Y j :=
    (h.box.at_mark y j _).1.trans (h.ranks x y j)
  refine ⟨h.box.score_strict,fun X ↦ ⟨fun x ↦ ⟨h.full X x,?_⟩,?_⟩,ord⟩
  · intro Y y pay j
    obtain ⟨Z,z,d⟩ := h.packs.cover y
    have le (i) := (h.box.at_mark z i _).1.mpr (d i)
    have a : w X ≤ w Z := fun i ↦ (ord X x Z z i).mp ((pay i).trans (le i))
    exact (le j).trans ((ord Z z X x j).mpr (h.maximal X x Z z a j))
  rintro ⟨x,po⟩
  obtain ⟨Z,z,c,_⟩ := h.box.corner_of_efficient x po
  apply h.ties X x Z z
  intro j
  obtain ⟨Y,y,d,e⟩ := c j
  exact ⟨Y,y,d,le_antisymm ((h.ranks y z j).mp (e ▸ h.honest y j))
    ((h.ranks z y j).mp (e.symm ▸ h.honest z j))⟩

/-- Minimal strict comparisons relative to every marked utility level. -/
theorem realize [Nonempty I] (h : Complete P w E) :
    ∃ u : I → Set G → ℕ, Exact P w u ∧ (∀ i, u i ∅ = 0) ∧
      (∀ i, FairDivision.DR (u i)) ∧
      ∀ X ∈ P, ∀ i A, u i (X i) < u i A ↔ Forced P w E X i A := by
  choose u m z d a using fun i ↦ Reserve.ordinal _ (h.raw.strict i)
  refine ⟨u,⟨m,?_,?_⟩,z,d,?_⟩
  · intro X; rw [h.raw.frontier]; simp only [Efficient,a]
  · intro X x Y y i; rw [a,h.raw.order X x Y y i]
  intro X x i A
  rw [← not_le,a,(h.box.at_mark x i A).1]
  exact not_not

end Complete
end FairMany.Atlas
