module

public import LeanSmallProblems.FairAtlasExact

/-! Converse and the least forced comparison relation for a fixed frontier. -/
@[expose] public section
namespace FairMany.Atlas
open Set
variable {I G : Type} {P : Set (Plan I G)} {w : Ranks I G} {E : Requests I G}
  {X Y : Plan I G} {i : I} {A : Set G} {u : I → Set G → ℕ}

lemma Exact.ticket (h : Exact P w u) (e : Respects P E u) (x : X ∈ P)
    (a : Ticket P w E X i A) : u i (X i) < u i A := by
  rcases a with r|⟨g,b,rfl⟩|⟨Z,z,b,rfl⟩
  · exact e _ x _ _ r
  · exact h.strict i (ssubset_insert b)
  exact lt_of_not_ge fun t ↦ b.not_ge ((h.order _ z _ x _).mp t)

lemma Exact.forced (h : Exact P w u) (e : Respects P E u) (x : X ∈ P)
    (a : Forced P w E X i A) : u i (X i) < u i A := by
  obtain ⟨Y,y,b,B,s,d⟩ := a
  exact ((h.order _ x _ y i).mpr b).trans_lt
    ((h.ticket e y d).trans_le ((h.strict i).monotone s))

variable [Finite I] [Finite G] [Nonempty I]

theorem Exact.complete (h : Exact P w u) (e : Respects P E u) : Complete P w E := by
  have a (Z) (z : Z ∈ P) := (h.frontier Z).mp z
  refine ⟨fun _ x ↦ (a _ x).1,?_,?_,?_⟩
  · intro X x Y y t i
    exact (h.order _ y _ x _).mp ((a X x).2 Y (a Y y).1.1
      (fun j ↦ (h.order _ x _ y _).mpr (t j)) i)
  · intro Y y X x d
    have eq (i) : u i (Y i) = u i (X i) := by
      obtain ⟨Z,z,m,n⟩ := d i
      rw [m]
      exact le_antisymm ((h.order _ z _ x _).mpr n.le) ((h.order _ x _ z _).mpr n.ge)
    apply (h.frontier Y).mpr
    refine ⟨y,fun Z z t i ↦ ?_⟩
    rw [eq]
    exact (a X x).2 Z z (fun j ↦ (eq j).ge.trans (t j)) i
  intro S o D d r
  obtain ⟨Z,z,c,po,b⟩ := extend h.strict d
  have g := (h.frontier Z).mpr ⟨⟨z,c⟩,po⟩
  refine ⟨Z,g,fun i s ↦ ?_⟩
  obtain ⟨x,t⟩ := r i s
  exact lt_of_not_ge fun l ↦ (h.ticket e x t).not_ge ((b i).trans ((h.order _ g _ x _).mpr l))

theorem complete_iff :
    Complete P w E ↔ ∃ u : I → Set G → ℕ, Exact P w u ∧ Respects P E u ∧
      (∀ i, u i ∅ = 0) ∧ ∀ i, FairDivision.DR (u i) := by
  constructor
  · intro h
    obtain ⟨v,a,z,d,k⟩ := h.realize
    exact ⟨v,a,fun X x i A b ↦ (k X x i A).mpr (assigned x b),z,d⟩
  rintro ⟨v,a,t,_⟩; exact a.complete t

theorem forced_iff (h : Complete P w E) (x : X ∈ P) :
    Forced P w E X i A ↔
      ∀ v : I → Set G → ℕ, Exact P w v → Respects P E v →
        (∀ j, v j ∅ = 0) → (∀ j, FairDivision.DR (v j)) → v i (X i) < v i A := by
  constructor
  · exact fun a _ m d _ _ ↦ m.forced d x a
  intro r
  obtain ⟨v,m,z,d,k⟩ := h.realize
  exact (k X x i A).mp (r v m (fun Y y j B t ↦ (k Y y j B).mpr (assigned y t)) z d)

def front (u : I → Set G → ℕ) := {X | Partitioned X ∧ Efficient u X}

def pay (u : I → Set G → ℕ) (X : Plan I G) (i : I) := u i (X i)

omit [Finite I] [Finite G] [Nonempty I] in
lemma exact_front (m : ∀ i, StrictMono (u i)) : Exact (front u) (pay u) u :=
  ⟨m,fun _ ↦ Iff.rfl,fun _ _ _ _ _ ↦ Iff.rfl⟩

end FairMany.Atlas
