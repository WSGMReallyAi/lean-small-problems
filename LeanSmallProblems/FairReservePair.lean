module

public import LeanSmallProblems.FairReserveRank

/-! Private compensation and a simultaneous gain for both partners. -/
@[expose] public section
namespace FairMany.Reserve.Pair
open Set

variable {G : Type*} {P : Pair G} {F : Bool → Set G}
  {i : Bool} {A B : Set G} [Finite G]

lemma compensate (m : P.Marks F) (a : ¬ P.T (!i) ⊆ A) :
    ∃ L ⊆ P.M, P.grade F i A ≤ P.grade F i L ∧ L.ncard ≤ A.ncard ∧ L ∩ P.center ⊆ A := by
  by_cases h : P.Residue i A
  · refine ⟨A ∩ P.T i,inter_subset_right.trans sdiff_subset,?_,ncard_inter_le_ncard_left _ _,
      fun _ t ↦ t.1.1⟩
    rw [grade,ite_eq_right a,ite_eq_left h]
    obtain ⟨D,t,r⟩ := h
    exact P.heavy F i ⟨D,t,subset_inter r sdiff_subset⟩
  by_cases u : P.Ticket F i A
  · obtain ⟨x,hx⟩ := (m i).1
    have xw := (m i).2 hx
    have out : x ∉ P.W i := fun t ↦ disjoint_left.mp (P.apart i) t xw
    refine ⟨insert x (P.W i),insert_subset (P.sub _ xw) (P.sub _),?_,?_,?_⟩
    · exact Nat.le_of_lt_succ (P.lower F i a h) |>.trans
        (P.redeem F i ⟨subset_insert _ _,x,mem_insert _ _,mem_insert_of_mem _ hx⟩)
    · obtain ⟨y,hy,q⟩ := u.2
      have no : y ∉ P.W i := by
        intro e
        rcases q with rfl|p
        · exact P.outside (P.sub _ e)
        exact disjoint_left.mp (P.apart i) e ((m i).2 p)
      rw [ncard_insert_of_notMem out]
      exact ncard_lt_ncard ⟨u.1,fun n ↦ no (n hy)⟩
    rintro y ⟨rfl|v,t⟩
    · exact False.elim (((P.central _ t).2 xw))
    exact False.elim (((P.central _ t).2 v))
  refine ⟨∅,empty_subset _,?_,by simp,by simp⟩
  rw [grade,ite_eq_right a,ite_eq_right h,ite_eq_right u]
  exact Nat.zero_le _

def fallback (P : Pair G) (i j : Bool) : Set G :=
  if j = i then insert P.z (P.W i) else P.T i

omit [Finite G] in
lemma fallback_fits (P : Pair G) (i : Bool) :
    Feasible (P.fallback i) ∧ ∀ j, P.fallback i j ⊆ insert P.z P.M := by
  have d : Disjoint (insert P.z (P.W i)) (P.T i) := disjoint_left.mpr fun x u v ↦ by
    rcases u with rfl|w
    · exact P.outside v.1
    exact v.2 w
  constructor
  · intro j l x h t
    unfold fallback at h t
    split at h <;> split at t
    · exact ‹j = i›.trans ‹l = i›.symm
    · exact False.elim (disjoint_left.mp d h t)
    · exact False.elim (disjoint_left.mp d t h)
    exact (show j = !i by simp [Bool.eq_not_iff,‹j ≠ i›]).trans
      (show l = !i by simp [Bool.eq_not_iff,‹l ≠ i›]).symm
  intro j
  unfold fallback; split
  · exact insert_subset_insert (P.sub _)
  exact sdiff_subset.trans (subset_insert _ _)

lemma local_plan {X : Bool → Set G} (s : P.Safe) (m : P.Marks F)
    (d : Feasible X) (a : ∀ j, ¬ P.T (!j) ⊆ X j) :
    (∃ L, Feasible L ∧ ∀ j, L j ⊆ P.M ∧ P.grade F j (X j) ≤ P.grade F j (L j) ∧
      (L j).ncard ≤ (X j).ncard) ∧
    (∃ R, Feasible R ∧ ∀ j, R j ⊆ insert P.z P.M ∧ P.grade F j (X j) < P.grade F j (R j)) := by
  classical
  have u : Disjoint (X true) (X false) := disjoint_left.mpr fun _ x y ↦
    Bool.false_ne_true (d y x)
  have low : ∃ i, P.grade F i (X i) = 0 :=
    (P.one_low F true s m u (a true) (a false)).elim (fun h ↦ ⟨_,h⟩) (fun h ↦ ⟨_,h⟩)
  obtain ⟨i,l⟩ := low
  constructor
  · choose T t v n _ using fun j ↦ compensate m (a j)
    let L j := if j = i then (∅ : Set G) else T j
    refine ⟨L,?_,?_⟩
    · intro j r x h z
      unfold L at h z
      split at h
      · contradiction
      split at z
      · contradiction
      exact (show j = !i by simp [Bool.eq_not_iff,‹j ≠ i›]).trans
        (show r = !i by simp [Bool.eq_not_iff,‹r ≠ i›]).symm
    intro j
    by_cases e : j = i
    · subst j; simp [L,l]
    simpa [L,e] using And.intro (t j) (And.intro (v j) (n j))
  refine ⟨P.fallback i,(fallback_fits P i).1,fun j ↦ ⟨(fallback_fits P i).2 j,?_⟩⟩
  by_cases e : j = i
  · subst j
    rw [l,fallback,ite_eq_left rfl]
    exact P.redeem F i ⟨subset_insert _ _,P.z,mem_insert _ _,mem_insert _ _⟩
  have flip : (!j) = i := by rw [Bool.not_eq_eq_eq_not]; simp [Bool.eq_not_iff,e]
  rw [fallback,ite_eq_right e,P.premium F j (A := P.T i) (by rw [flip])]
  rw [grade,ite_eq_right (a j)]
  split_ifs <;> decide

end FairMany.Reserve.Pair
