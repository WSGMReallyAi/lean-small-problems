module

public import LeanSmallProblems.FairLabelCost

/-! Excess mass requires a holder of the same label. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G}
  {X : I × Bool → Set G} {a b : I} {i : Bool} [Finite G] [Finite I]

omit [Finite I] in
lemma two_size {T : Set G} {B : Bool → Set G} (h : Feasible B) (o : ∀ i, B i ⊆ T) :
    (B true).ncard + (B false).ncard ≤ T.ncard := by
  rw [← ncard_union_eq (show Disjoint (B true) (B false) from
    disjoint_left.mpr fun _ y z ↦ Bool.false_ne_true (h z y))]
  exact ncard_le_ncard (union_subset (o _) (o _))

theorem Supply.holder (s : Supply D C) (w : Weak D X) (big : 4 * k + 3 < mass X b) :
    ∃ a i, (D a).z = (D b).z ∧ (D a).z ∈ X (a, i) := by
  classical
  let := Fintype.ofFinite I
  by_contra no
  obtain ⟨p,po,fair⟩ := w
  obtain ⟨R,r,sub,pay,j,gain⟩ := can_get p.1 fair b
  let Y (u : I × Bool) := if u.1 = b then R u.2 else X u
  have eq (i) : Y (b,i) = R i := by simp [Y]
  have move (u) : market D u (X u) ≤ market D u (Y u) := by
    rcases u with ⟨g,i⟩
    by_cases h : g = b
    · subst g; rw [eq]; exact pay i
    simp [Y,h]
  have f : Feasible (fun j ↦ Y j ∩ core D j) := by
    have bad {g i l x} (n : g ≠ b) (u : x ∈ X (g,i)) (v : x ∈ core D (g,i))
        (t : x ∈ core D (b,l)) : False := by
      have a : x = (D g).z := s.unique_core v t n
      have c : x = (D b).z := s.unique_core t v (Ne.symm n)
      exact no ⟨g,i,a.symm.trans c,a ▸ u⟩
    rintro ⟨g,i⟩ ⟨h,l⟩ x ⟨u,v⟩ ⟨t,o⟩
    by_cases m : g = b
    · subst g
      by_cases n : h = b
      · subst h; rw [eq] at u t; rw [r u t]
      exact False.elim (bad n (by simpa [Y,n] using t) o v)
    by_cases n : h = b
    · subst h; exact False.elim (bad m (by simpa [Y,m] using u) v o)
    exact p.1 (x := x) (by simpa [Y,m] using u) (by simpa [Y,n] using t)
  have t := Flow.necessary p po responds (fun q ↦ (D q.1).strict _) f move
  have le : Flow.cost Y ≤ Flow.cost X := by
    have form (Z : I × Bool → Set G) : Flow.cost Z = ∑ g, mass Z g := by
      rw [Flow.cost,Fintype.sum_prod_type]; simp [mass,add_comm]
    rw [form,form]
    apply Finset.sum_le_sum
    intro g _
    by_cases h : g = b
    · subst g
      have c := two_size r sub
      rw [ncard_insert_of_notMem (D b).outside,(D b).size] at c
      change (Y (b,true)).ncard + (Y (b,false)).ncard ≤ _
      rw [eq,eq]; omega
    simp [mass,Y,h]
  have back := t.2 (le_antisymm t.1 le) (b,j)
  rw [eq] at back
  exact gain.not_ge back

theorem Supply.label_limit (s : Supply D C) (hk : 0 < k) (w : Weak D X)
    (z : (D a).z ∈ X (a, i)) (same : (D b).z = (D a).z) (ne : b ≠ a) :
    mass X a + mass X b ≤ 2 * (4 * k + 3) ∧ mass X b ≤ 4 * k + 3 + 2 * k := by
  obtain ⟨_,S,h,⟨L,l,sub,wL,_⟩,small⟩ := s.release hk w z
  obtain ⟨R,r,m,wR,gain⟩ := can_get w.1.1 w.2.2 b
  have sl := two_size l sub
  have sr := two_size r m
  rw [ncard_insert_of_notMem (D b).outside,(D b).size] at sr
  have size := ncard_le_ncard h
  rw [(D a).size] at size
  have t := exchange_of_unique (fun _ _ _ ↦ s.unique_core) same w.1 w.2.1 z ne l r
    (fun j _ u ↦ False.elim ((D a).outside (h (sub j u)))) wL wR gain
  omega

end FairMany.PairBlock
