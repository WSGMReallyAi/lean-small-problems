module

public import LeanSmallProblems.FairAtlasForced
public import LeanSmallProblems.FairFlowFill

/-! Exact projection of the Pareto frontier on every participation set. -/
@[expose] public section
namespace FairMany.Atlas
open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {X Y : I → Set G} {S J : Set I}

def live (X : I → Set G) := {i | (X i).Nonempty}
noncomputable def used (X : I → Set G) := (⋃ i, X i).ncard

lemma absent (X : I → Set G) {i} (e : i ∉ live X) : X i = ∅ :=
  eq_empty_of_forall_notMem fun _ a ↦ e ⟨_,a⟩

lemma live_mono (m : ∀ i, StrictMono (u i)) (a : ∀ i, u i (X i) ≤ u i (Y i)) :
    live X ⊆ live Y := by
  intro i b
  by_contra n
  have sub : Y i ⊂ X i := by
    rw [absent Y n]
    exact ⟨empty_subset _,fun h ↦ b.ne_empty (Subset.antisymm h (empty_subset _))⟩
  exact (m i sub).not_ge (a i)

/-- Keep precisely the initially active participants while moving to global PO. -/
theorem extend_face [Finite I] [Finite G] (m : ∀ i, StrictMono (u i))
    (x : Feasible X) (pos : (live X).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = live X ∧ ∀ i, u i (X i) ≤ u i (Y i) := by
  classical
  let val (Z : I → Set G) (i : I) := u i (Z i)
  let S := live X
  obtain ⟨Y,⟨y,sub,e⟩,best⟩ := Set.Finite.exists_maximalFor val
    {Z | Feasible Z ∧ live Z ⊆ S ∧ val X ≤ val Z} (toFinite _) ⟨X,x,Subset.rfl,le_rfl⟩
  have eq : live Y = S := Subset.antisymm sub (live_mono m e)
  obtain ⟨j,h⟩ := pos
  have pay (Z : I → Set G) (z : Feasible Z) (a : ∀ i ∈ S, val Y i ≤ val Z i) :
      ∀ i ∈ S, val Z i ≤ val Y i := by
    let W i := if i ∈ S then Z i else ∅
    have b (i) : W i ⊆ Z i := by unfold W; split <;> simp
    have c : val Y ≤ val W := by
      intro i
      by_cases t : i ∈ S
      · simpa [val,W,t] using a i t
      have n : i ∉ live Y := fun w ↦ t (sub w)
      simp [val,W,t,absent Y n]
    have d : live W ⊆ S := by
      intro i r
      by_contra t
      exact r.ne_empty (by simp [W,t])
    have g := best (j := W) ⟨fun i l _ p q ↦ z (b i p) (b l q),d,e.trans c⟩ c
    intro i t
    simpa [val,W,t] using g i
  have covered (Z : I → Set G) (z : Feasible Z) (a : val Y ≤ val Z) (g : G) :
      ∃ i ∈ S, g ∈ Z i := by
    by_contra! miss
    let V i := if i = j then insert g (Z i) else if i ∈ S then Z i else ∅
    have v : Feasible V := by
      intro i k r p q
      unfold V at p q
      split_ifs at p q <;> grind [Feasible]
    have b (i) (t : i ∈ S) : val Y i ≤ val V i := by
      refine (a i).trans ((m i).monotone ?_)
      unfold V
      split <;> simp
    have strict : Z j ⊂ V j := by simp [V,ssubset_insert (miss j h)]
    exact (m j strict).not_ge ((pay V v b j h).trans (a j))
  refine ⟨Y,⟨y,fun g ↦ ?_⟩,?_,eq,e⟩
  · obtain ⟨i,_,d⟩ := covered Y y le_rfl g
    exact ⟨i,d⟩
  intro Z z a i
  by_cases t : i ∈ S
  · exact pay Z z (fun l _ ↦ a l) i t
  have b : Z i ⊆ Y i := by
    intro g l
    obtain ⟨k,w,d⟩ := covered Z z a g
    exact False.elim (t (z d l ▸ w))
  exact (m i).monotone b

variable [Finite I] [Finite G]

lemma fill_face (x : Feasible X) (j : live X ⊆ S)
    (cap : used X + (S \ live X).ncard ≤ Nat.card G) :
    ∃ Y, Feasible Y ∧ live Y = S ∧ ∀ i, X i ⊆ Y i := by
  classical
  let := Fintype.ofFinite I
  let a i := (X i).ncard + if i ∈ S \ live X then 1 else 0
  have eq : Finset.univ.filter (fun i ↦ i ∈ S ∧ i ∉ live X) =
      S.toFinset \ (live X).toFinset := by ext; simp
  have sum : ∑ i, a i ≤ Nat.card G := by
    rw [show (∑ i, a i) = used X + (S \ live X).ncard by
      simp [a,Finset.sum_add_distrib,x.sum_sizes,used,← Finset.sum_filter,
        Set.ncard_eq_toFinset_card',eq]]
    exact cap
  obtain ⟨Y,y,h,e⟩ := x.fill_sizes a (fun _ ↦ Nat.le_add_right _ _) sum
  refine ⟨Y,y,?_,h⟩
  ext i
  change (Y i).Nonempty ↔ i ∈ S
  rw [← ncard_pos (toFinite _),e]
  by_cases b : i ∈ live X
  · have := (ncard_pos (toFinite _)).mpr b
    simp [a,b,j b,this]
  by_cases t : i ∈ S <;> simp [a,b,absent X b,t]

lemma spent [DecidablePred (· ∈ J)] (x : Feasible X) :
    used (fun i ↦ if i ∈ J then X i else ∅) + (live X \ J).ncard ≤ Nat.card G := by
  classical
  let := Fintype.ofFinite I
  let W i := if i ∈ J then X i else ∅
  have sub (i) : W i ⊆ X i := by unfold W; split <;> simp
  have y : Feasible W := fun i k _ a b ↦ x (sub i a) (sub k b)
  have le (i) : (W i).ncard + (if i ∈ live X \ J then 1 else 0) ≤ (X i).ncard := by
    by_cases t : i ∈ J
    · simp [W,t]
    by_cases b : i ∈ live X
    · simpa [W,t,b] using (show 1 ≤ (X i).ncard from (ncard_pos (toFinite _)).mpr b)
    simp [W,t,b]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ le i)
  rw [Finset.sum_add_distrib,x.sum_sizes,y.sum_sizes] at h
  have z := h.trans (ncard_le_card _)
  have eq : Finset.univ.filter (fun a ↦ a ∈ live X ∧ a ∉ J) =
      (live X).toFinset \ J.toFinset := by ext; simp
  simpa [used,W,eq,← Finset.sum_filter,Set.ncard_eq_toFinset_card'] using z

end FairMany.Atlas
