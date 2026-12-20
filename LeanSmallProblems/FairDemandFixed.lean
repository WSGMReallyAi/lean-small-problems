module

public import LeanSmallProblems.FairDemandMasks

/-! Joint realization on a prescribed partition, including empty bundles. -/
@[expose] public section
namespace FairMany.Deletion
open Set Reserve
variable {I G : Type*} {p : Table I} {X : I → Set G} {K : Masks I G}

lemma Fits.efficient [Finite G] (f : Fits p X K) (v : Valid p) (x : Partitioned X) :
    Efficient (value (grade X K)) X := by
  intro Y y pay
  let A := {i | ¬ X i ⊆ Y i}
  have all (i) : X i ⊆ Y i := by
    by_contra e
    obtain ⟨b,hb,t⟩ := v.sink A ⟨i,e⟩
    have safe : Safe X K b (Y b) := by
      intro j
      by_cases h : j ∈ A
      · exact f.free (t j h) _
      have s : X j ⊆ Y j := not_not.mp h
      exact ⟨{b},rfl,fun _ w ↦ ⟨f.sub _ _ w,fun a ↦ h ((y (s (f.sub _ _ w)) a).symm ▸ hb)⟩⟩
    have miss : ¬ X b ⊆ Y b := hb
    exact (gain (v := grade X K) (i := b) (B := Y b) (D := X b)
      (by rw [f.own v x.1]; simp [grade,safe,miss])).not_ge (pay b)
  intro i
  apply (strict (grade_mono X K i)).monotone
  intro g h
  obtain ⟨j,b⟩ := x.2 g
  exact y (all j b) h ▸ b

def Realizes (p : Table I) (X : I → Set G) :=
  ∃ u : I → Set G → ℕ, (∀ i, StrictMono (u i)) ∧ (∀ i, u i ∅ = 0) ∧
    (∀ i, FairDivision.DR (u i)) ∧ Efficient u X ∧ Records p u X

theorem Fits.realize [Finite G] (f : Fits p X K) (v : Valid p) (x : Partitioned X) :
    Realizes p X := by
  let w := value (grade X K)
  choose u m z dr eq using fun i ↦ ordinal (w i) (strict (grade_mono X K i))
  refine ⟨u,m,z,dr,?_,?_⟩
  · intro Y y pay i
    exact (eq i _ _).mpr (f.efficient v x Y y (fun j ↦ (eq j _ _).mp (pay j)) i)
  intro j S l
  rw [← f.records v x.1 j S l]
  simp only [Pass,eq,w]

theorem fixed_iff [Finite I] [Finite G] (x : Partitioned X) :
    Realizes p X ↔ Valid p ∧ ∃ K, Fits p X K := by
  constructor
  · rintro ⟨u,m,_,_,po,r⟩
    exact ⟨r.valid m x.1 po,r.fits m⟩
  rintro ⟨v,K,f⟩
  exact f.realize v x

end FairMany.Deletion
