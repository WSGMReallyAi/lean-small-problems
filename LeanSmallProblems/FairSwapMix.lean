module

public import LeanSmallProblems.FairSwapStock

/-! Keep packages from X outside a chosen family of components,
and take packages from Y on those components. -/
@[expose] public section
namespace FairMany.Swap
open Set Growing

variable {I G : Type*} {X Y : I → Set G} {O S T : Set I}
  {A B : Set G} {f : I → I} {i j : I} {x : G}

def others (i j : I) : Set I := {i,j}ᶜ
lemma other (q : I) : q ∈ others i j ↔ q ≠ i ∧ q ≠ j := by simp [others]

def busy (X Y : I → Set G) (f : I → I) (O S : Set I) :=
  Items X (zone f O Sᶜ) ∪ Items Y (zone f O S)

lemma flip_busy (X Y : I → Set G) (f : I → I) (O S : Set I) :
    busy X Y f O S = busy Y X f O Sᶜ := by simp [busy, union_comm]

lemma cross (h : Grouping X Y O univ f) :
    Disjoint (Items X (zone f O Sᶜ)) (Items Y (zone f O S)) := by
  apply disjoint_left.mpr
  rintro x ⟨l,p,a⟩ ⟨m,q,b⟩
  exact p.2 (by rw [h.together (mem_univ x) p.1 a q.1 b]; exact q.2)

theorem splice (p : Feasible X) (q : Feasible Y) (n : i ≠ j)
    (h : Grouping X Y (others i j) univ f) (d : Disjoint A B)
    (a : Disjoint A (busy X Y f (others i j) S))
    (b : Disjoint B (busy X Y f (others i j) S)) :
    ∃ W, Feasible W ∧ W i = A ∧ W j = B ∧
      ∀ l ∈ others i j, W l = X l ∨ W l = Y l := by
  classical
  let W l := if l = i then A else if l = j then B else if f l ∈ S then Y l else X l
  have wi : W i = A := by simp [W]
  have wj : W j = B := by simp [W,n.symm]
  have old (l) (e : l ∈ others i j) : W l = if f l ∈ S then Y l else X l := by
    rw [other] at e
    simp [W,e.1,e.2]
  have inside {l x} (e : l ∈ others i j) (z : x ∈ W l) :
      x ∈ busy X Y f (others i j) S := by
    rw [old l e] at z
    split at z
    · exact .inr ⟨l,⟨e,by assumption⟩,z⟩
    exact .inl ⟨l,⟨e,by assumption⟩,z⟩
  have left (l x) (z : x ∈ W l) (u : x ∈ A) : l = i := by
    by_contra t
    by_cases e : l = j
    · exact disjoint_left.mp d u (by rwa [e,wj] at z)
    exact disjoint_left.mp a u (inside ((other _).mpr ⟨t,e⟩) z)
  have right (l x) (z : x ∈ W l) (u : x ∈ B) : l = j := by
    by_contra t
    by_cases e : l = i
    · exact disjoint_left.mp d (by rwa [e,wi] at z) u
    exact disjoint_left.mp b u (inside ((other _).mpr ⟨e,t⟩) z)
  refine ⟨W,?_,wi,wj,fun l e ↦ by rw [old l e]; split <;> simp⟩
  intro l m x u v
  by_cases e : l ∈ others i j
  · by_cases r : m ∈ others i j
    · rw [old l e] at u
      rw [old m r] at v
      split at u <;> split at v
      · exact q u v
      · exact False.elim (disjoint_left.mp (cross (S := S) h)
          ⟨m,⟨r,by assumption⟩,v⟩ ⟨l,⟨e,by assumption⟩,u⟩)
      · exact False.elim (disjoint_left.mp (cross (S := S) h)
          ⟨l,⟨e,by assumption⟩,u⟩ ⟨m,⟨r,by assumption⟩,v⟩)
      exact p u v
    have : m = i ∨ m = j := by change m ∈ ({i,j} : Set I); exact not_not.mp r
    rcases this with e|e <;> subst m
    · exact left l _ u (by rwa [wi] at v)
    exact right l _ u (by rwa [wj] at v)
  have : l = i ∨ l = j := by change l ∈ ({i,j} : Set I); exact not_not.mp e
  rcases this with e|e <;> subst l
  · exact (left m _ v (by rwa [wi] at u)).symm
  exact (right m _ v (by rwa [wj] at u)).symm

lemma avoids (p : Feasible X) (q : Feasible Y) (a : i ∉ O) (b : j ∉ O) :
    Disjoint (X i ∩ Y j) (busy X Y f O S) := by
  apply disjoint_left.mpr
  rintro x ⟨z,t⟩ (⟨l,g,v⟩|⟨l,g,v⟩)
  · exact a (p v z ▸ g.1)
  exact b (q v t ▸ g.1)

lemma available {l : I} (p : Feasible X) (q : Feasible Y) (a : i ∉ O) (b : j ∉ O)
    (h : l ∈ O) (r : f l ∈ S) (z : x ∈ X l) (t : x ∈ Y j) :
    x ∈ (Y j \ X i) \ busy X Y f O S := by
  refine ⟨⟨t,fun e ↦ a (p z e ▸ h)⟩,?_⟩
  rintro (⟨m,g,v⟩|⟨m,g,v⟩)
  · exact g.2 (by rwa [p v z])
  exact b (q v t ▸ g.1)

variable [Finite G]

lemma count_left (p : Feasible X) (q : Feasible Y) (a : i ∉ O) (b : j ∉ O)
    (m : S ⊆ marks X f O (Y j)) :
    S.ncard + (X i ∩ Y j).ncard ≤ (Y j \ busy X Y f O S).ncard := by
  have z := marks_bound p m (fun l h r _ u v ↦ available p q a b h r u v)
  have d : Disjoint ((Y j \ X i) \ busy X Y f O S) (X i ∩ Y j) :=
    disjoint_left.mpr fun _ v w ↦ v.1.2 w.1
  have sub : ((Y j \ X i) \ busy X Y f O S) ∪ (X i ∩ Y j) ⊆ Y j \ busy X Y f O S := by
    rintro x (u|u)
    · exact ⟨u.1.1,u.2⟩
    exact ⟨u.2,disjoint_left.mp (avoids p q a b) u⟩
  have t := ncard_le_ncard sub
  rw [ncard_union_eq d] at t
  exact (Nat.add_le_add_right z _).trans t


lemma count_right (p : Feasible X) (q : Feasible Y) (a : i ∉ O) (b : j ∉ O)
    (ne : i ≠ j) (m : T ⊆ marks Y f O (X i)) (d : Disjoint S T) :
    T.ncard + (X i ∩ Y i).ncard ≤ ((X i \ Y j) \ busy X Y f O S).ncard := by
  let A := ((X i \ Y j) \ busy X Y f O S)
  have z : T.ncard ≤ (A \ Y i).ncard := by
    apply marks_bound q m
    intro l h r x u v
    have g := available q p b a h (show f l ∈ Sᶜ from disjoint_left.mp d.symm r) u v
    rw [← flip_busy] at g
    exact ⟨g,fun t ↦ a (q u t ▸ h)⟩
  have sub : (A \ Y i) ∪ (X i ∩ Y i) ⊆ A := by
    rintro x (h|h)
    · exact h.1
    exact ⟨⟨h.1,fun v ↦ ne (q h.2 v)⟩,disjoint_left.mp (avoids p q a a) h⟩
  have t := ncard_le_ncard sub
  rw [ncard_union_eq (show Disjoint (A \ Y i) (X i ∩ Y i) from
    disjoint_left.mpr fun _ u v ↦ u.2 v.2)] at t
  exact (Nat.add_le_add_right z _).trans t

end FairMany.Swap
