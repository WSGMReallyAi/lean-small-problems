module

public import LeanSmallProblems.FairRelease
public import LeanSmallProblems.FairCover

/-! Completing a partial Pareto optimum without changing its utilities.
The envy-graph step follows Mackenzie and Suzuki (arXiv:2607.17811,
Theorem 4.4), with a single deletion for all observers of a target. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {X : I → Set G} {F : I → Set G → Prop}

def shared (F : I → Set G → Prop) (u : I → Set G → R) (X : I → Set G) :=
  ∀ j, ∃ D ⊆ X j, F j D ∧ ∀ i, u i (X j \ D) ≤ u i (X i)

omit [Finite G] in
theorem source [Nonempty I] (x : Feasible X) (po : Efficient u X) :
    ∃ j, ∀ i, u i (X j) ≤ u i (X i) := by
  classical
  by_contra! bad
  choose f envy using bad
  obtain ⟨T,_,⟨p,hp⟩,cl,inj⟩ := Growing.cycle_in univ_nonempty f (mapsTo_univ _ _)
  have back : T ⊆ f '' T := by
    apply (eq_of_subset_of_ncard_le cl.image_subset (by rw [inj.ncard_image])).symm.subset
  choose! g mem eq using fun i (h : i ∈ T) ↦ (show ∃ a ∈ T, f a = i from back h)
  let W i := if i ∈ T then X (g i) else X i
  have feas : Feasible W := by
    intro i j a r s
    unfold W at r s
    split at r <;> split at s
    · rename_i b c
      exact (eq i b).symm.trans ((congrArg f (x r s)).trans (eq j c))
    · rename_i b c
      exact False.elim (c (x r s ▸ mem i b))
    · rename_i b c
      exact False.elim (b ((x r s).symm ▸ mem j c))
    exact x r s
  have strict (i) (h : i ∈ T) : u i (X i) < u i (W i) := by
    have w := envy (g i)
    rw [eq i h] at w
    simpa [W,h] using w
  apply (strict p hp).not_ge
  refine po W feas (fun i ↦ ?_) p
  by_cases h : i ∈ T
  · exact (strict i h).le
  simp [W,h]

theorem complete [Nonempty I] (m : ∀ i, Monotone (u i)) (single : ∀ j g, F j {g})
    (x : Feasible X) (po : Efficient u X) (fair : shared F u X) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ shared F u Y ∧
      ∀ i, X i ⊆ Y i ∧ u i (Y i) = u i (X i) := by
  classical
  obtain ⟨Y,⟨y,v,h⟩,maxi⟩ := Set.Finite.exists_maximalFor id
    {Y | Feasible Y ∧ X ≤ Y ∧ shared F u Y} (toFinite _) ⟨X,x,le_rfl,fair⟩
  have up (i) := m i (show X i ⊆ Y i from v i)
  have e : Efficient u Y := fun Z z f i ↦
    (po Z z (fun j ↦ (up j).trans (f j)) i).trans (up i)
  refine ⟨Y,⟨y,?_⟩,e,h,fun i ↦ ⟨v i,le_antisymm (po Y y up i) (up i)⟩⟩
  intro g
  by_contra! free
  obtain ⟨j,s⟩ := source y e
  let W i := if i = j then insert g (Y j) else Y i
  have grow : Y ≤ W := by
    intro i; by_cases a : i = j <;> simp [W,a]
  have w : Feasible W := by
    intro i l a b c
    unfold W at b c
    split_ifs at b c <;> grind [Feasible]
  have safe : shared F u W := by
    intro l
    by_cases lj : l = j
    · subst l
      refine ⟨{g},by simp [W],single j g,fun i ↦ ?_⟩
      have t : W j \ {g} ⊆ Y j := by simp [W]
      exact ((m i t).trans (s i)).trans (m i (grow i))
    obtain ⟨D,p,q,r⟩ := h l
    rw [show W l = Y l by simp [W,lj]]
    exact ⟨D,p,q,fun i ↦ (r i).trans (m i (grow i))⟩
  exact free j ((maxi (j := W) ⟨w,v.trans grow,safe⟩ grow) j (show g ∈ W j by simp [W]))

end FairMany.Envelope
