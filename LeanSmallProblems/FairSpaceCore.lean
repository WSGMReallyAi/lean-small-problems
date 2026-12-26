module

public import LeanSmallProblems.FairSpaceGift

/-! Shortage certificates can be restricted to people with a shortage
and can then be combined without charging any singleton twice. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def Net (u : I → Set G → R) (F : I → Set G) (q : I) (S : Set I) :=
  q ∈ S ∧ ∃ Y, Meets u F Y ∧
    ∀ i ∈ S, ∀ a, u i (F i) ≤ u i {a} → ∃ j ∈ S, j ≠ q ∧ Y j = {a}

lemma Net.short (g : Net u F q S) : Short u F q := by
  obtain ⟨p,Y,m,f⟩ := g
  exact ⟨S,Y,p,m,f⟩

lemma Net.union (g : Net u F q S) (n : Net u F p T) : Net u F q (S ∪ T) := by
  classical
  obtain ⟨b,X,x,h⟩ := g
  obtain ⟨_,Y,y,k⟩ := n
  let Z (l : I) := if l ∈ S then X l else Y l
  have use (l) (v : l ∈ S) (a) (d : u l (F l) ≤ u l {a}) :
      ∃ j ∈ S ∪ T, j ≠ q ∧ Z j = {a} := by
    obtain ⟨j,s,t,r⟩ := h l v a d
    exact ⟨j,Or.inl s,t,by simp [Z,s,r]⟩
  refine ⟨Or.inl b,Z,?_,?_⟩
  · intro l; unfold Z; split
    · exact x l
    exact y l
  rintro l (s|s) a t
  · exact use l s a t
  obtain ⟨j,w,_,e⟩ := k l s a t
  by_cases d : j ∈ S
  · exact use j d a (by rw [← e]; exact y _)
  exact ⟨j,Or.inr w,fun r ↦ d (r.symm ▸ b),by simp [Z,d,e]⟩

lemma Net.same (n : Net u F q S) (e : ∀ l ∈ S, u l (H l) = u l (F l)) :
    Net u H q S := by
  classical
  obtain ⟨d,Y,y,a⟩ := n
  let Z (l : I) := if l ∈ S then Y l else H l
  refine ⟨d,Z,?_,?_⟩
  · intro l
    by_cases g : l ∈ S
    · simpa [Z,g,e _ g] using y l
    simp [Z,g]
  intro l g b t
  rw [e _ g] at t
  obtain ⟨j,v,w,d⟩ := a l g b t
  exact ⟨j,v,w,by simp [Z,v,d]⟩

lemma lower_reach (m : Meets u F H) (v : q ∈ Reach u H X p) :
    q ∈ Reach u F X p :=
  fun S h ↦ v S fun l d j g ↦ h l d j ((m l).trans g)

variable [Finite I]

theorem core (v : ∀ j, u j ∅ < u j (F j)) (g : Short u F q) :
    ∃ S, S ⊆ tightGroup u F ∧ Net u F q S := by
  classical
  obtain ⟨T,Y,d,m,w⟩ := g
  let S := Reach u F (offer Y Tᶜ) q
  have inside (l i) (b : u i (F i) ≤ u i (offer Y Tᶜ l)) : l ∈ T := by
    by_contra r
    rw [show offer Y Tᶜ l = ∅ by simp [offer,r]] at b
    exact (v i).not_ge b
  have sub : S ⊆ T := fun _ a ↦ a T (fun _ _ l e ↦ inside l _ e) d
  have root : q ∈ S := root_mem _ _ _ _
  refine ⟨S,?_,root,Y,m,?_⟩
  · intro i a
    obtain ⟨f,b,e,h⟩ := Growing.move a
    have fine (l) (k : l ≠ i) : u l (F l) ≤ u l (Y (f l)) := by
      rcases h _ k with t|t
      · rw [← t]; exact m l
      rwa [offer_eq Y (notMem_compl_iff.mpr (inside _ _ t))] at t
    have ft (l) (s : l ∈ T) : f l ∈ T := by
      by_cases y : l = i
      · rwa [y,e]
      rcases h _ y with z|z
      · rwa [← z]
      exact inside _ _ z
    let u' (l : ↥T) : ↥T := ⟨f l.val,ft l.val l.property⟩
    have inj : Function.Injective u' := fun _ _ y ↦ Subtype.ext (b (congrArg Subtype.val y))
    let Z (l) := if l = i then F l else Y (f l)
    refine ⟨T,Z,sub a,?_,?_⟩
    · intro l
      unfold Z; split
      · exact le_rfl
      exact fine l (by assumption)
    intro l s x r
    obtain ⟨j,y,k,z⟩ := w _ s x r
    obtain ⟨p,t⟩ := Finite.surjective_of_injective inj ⟨j,y⟩
    have c : f p.val = j := congrArg Subtype.val t
    have ne : p.val ≠ i := fun h ↦ k (c.symm.trans ((congrArg f h).trans e))
    exact ⟨p.val,p.property,ne,by simp [Z,ne,c,z]⟩
  intro l s x r
  obtain ⟨j,y,k,z⟩ := w l (sub s) x r
  exact ⟨j,closed_reach _ _ _ _ l s j (by
    rw [offer_eq Y (notMem_compl_iff.mpr y),z]; exact r),k,z⟩

theorem net (v : ∀ l, u l ∅ < u l (F l)) (g : Short u F q) :
    Net u F q (tightGroup u F) := by
  obtain ⟨S,s,t⟩ := core v g
  obtain ⟨T,⟨b,n⟩,p⟩ := Set.Finite.exists_maximalFor id
    {T | T ⊆ tightGroup u F ∧ Net u F q T} (by toFinite_tac) ⟨S,s,t⟩
  have y : tightGroup u F ⊆ T := by
    intro l r
    obtain ⟨D,z,w⟩ := core v (show Short u F l from r)
    exact (show T ∪ D ⊆ T from p (j := T ∪ D)
      ⟨union_subset b z,n.union w⟩ subset_union_left) (Or.inr w.1)
  rwa [Subset.antisymm y b]

end FairMany.Space
