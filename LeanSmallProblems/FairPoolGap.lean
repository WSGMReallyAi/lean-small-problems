module

public import LeanSmallProblems.FairPoolRange

/-! Free transfers under exact envy-freeness. A pair that lacks a private
good cannot keep a redundant common item or an ordinary foreign good. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G]

theorem Supply.no_spare (s : Supply D C) (p : Partitioned X)
    (po : Efficient (exchangeable D C) X) {g : I}
    (gap : ¬ (D g).M ⊆ X (g, true) ∪ X (g, false)) (i : Bool)
    {y : G} (m : y ∈ X (g, i)) (out : y ∉ (D g).M) :
    y ∈ C ∧ (∀ t ∈ X (g,i) ∩ C, t = y) ∧ 0 < (D g).rank C i (X (g,i)) := by
  classical
  obtain ⟨x,h,miss⟩ := Set.not_subset.mp gap
  have no (b : Bool) : x ∉ X (g,b) := by cases b <;> exact fun w ↦ miss (by simp [w])
  by_contra bad
  let Y j := Equiv.swap x y ⁻¹' X j
  have f : Feasible Y := fun _ _ _ a b ↦ p.1 a b
  have keep (j : I × Bool) : X j ∩ (D j.1).M ⊆ Y j := by
    intro t u
    have tx : t ≠ x := by
      rintro rfl
      have same : j.1 = g := by
        by_contra n
        exact disjoint_left.mp (s.apart n) u.2 h
      exact no j.2 (by rw [← same]; exact u.1)
    have ty : t ≠ y := by
      rintro rfl
      have same := p.1 u.1 m
      exact out (by rw [same] at u; exact u.2)
    simpa [Y,Equiv.swap_apply_of_ne_of_ne tx ty] using u.1
  have share (j : I × Bool) (pos : 0 < (D j.1).rank C j.2 (X j)) :
      (X j ∩ C).Nonempty → (Y j ∩ C).Nonempty := by
    rintro ⟨t,a,b⟩
    have aux {v} (l : v ∈ X j) (r : v ∈ C) (n : v ≠ y) : (Y j ∩ C).Nonempty := by
      have vx : v ≠ x := fun e ↦ disjoint_left.mp (s.sep g) h (e ▸ r)
      exact ⟨v,by simpa [Y,Equiv.swap_apply_of_ne_of_ne vx n] using l,r⟩
    by_cases e : t = y
    · subst t
      have same := p.1 a m
      have u : ¬ ∀ t ∈ X (g,i) ∩ C, t = y := fun v ↦ bad ⟨b,v,by rw [same] at pos; exact pos⟩
      push Not at u
      obtain ⟨v,l,r⟩ := u
      exact aux (same.symm ▸ l.1) l.2 r
    exact aux a b e
  have size (j) : (Y j).ncard = (X j).ncard :=
    ncard_preimage_of_injective_subset_range (Equiv.swap x y).injective
      (by simp [(Equiv.swap x y).surjective.range_eq])
  have pay (j) : exchangeable D C j (X j) ≤ exchangeable D C j (Y j) := by
    by_cases pos : 0 < (D j.1).rank C j.2 (X j)
    case neg =>
      have l : (D j.1).rank C j.2 (X j) ≤ (D j.1).rank C j.2 (Y j) := by omega
      have t : (D j.1).localSize (X j) ≤ (D j.1).localSize (Y j) :=
        ncard_le_ncard (subset_inter (keep j) inter_subset_right)
      rcases l.eq_or_lt with e|e
      · refine Prod.Lex.toLex_le_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_le_toLex.mpr ?_⟩)
        exact t.eq_or_lt.elim (fun h ↦ .inr ⟨h,(size j).ge⟩) .inl
      exact ((D j.1).rank_gain e).le
    apply s.substitutes j _ _ (keep j) _ (size j).ge
    change min 1 (X j ∩ C).ncard ≤ min 1 (Y j ∩ C).ncard
    have : 0 < (X j ∩ C).ncard → 0 < (Y j ∩ C).ncard := by
      exact fun h ↦ (ncard_pos (toFinite _)).mpr (share j pos ((ncard_pos (toFinite _)).mp h))
    omega
  have gain : (D g).localSize (X (g,i)) < (D g).localSize (Y (g,i)) := by
    refine ncard_lt_ncard ?_
    exact ⟨subset_inter (keep (g,i)) inter_subset_right,fun a ↦
      no i (a (show x ∈ Y (g,i) ∩ (D g).M from ⟨by simpa [Y] using m,h⟩)).1⟩
  have back := po Y f pay (g,i)
  have eq := le_antisymm ((D g).rank_le back) ((D g).rank_le (pay (g,i)))
  exact gain.not_ge ((D g).local_tie back eq).1

def Perfect (D : I → PairBlock G k) (C : Set G) (X : I × Bool → Set G) :=
  Partitioned X ∧ Efficient (exchangeable D C) X ∧
    ∀ i j, exchangeable D C i (X j) ≤ exchangeable D C i (X i)

lemma Supply.at_most_one (s : Supply D C) (e : Perfect D C X) (g : I) (i : Bool) :
    (X (g,i) ∩ C).ncard ≤ 1 := by
  apply (ncard_le_one_iff_subsingleton).mpr
  intro x h y t
  have sub : X (g,i) ⊆ X (g, true) ∪ X (g, false) := by
    cases i
    · exact subset_union_right
    exact subset_union_left
  have gap := s.has_gap e.1.1 e.2.1 e.2.2 (g := g) ⟨x,sub h.1,h.2⟩
  exact (s.no_spare e.1 e.2.1 gap i t.1
    (fun m ↦ disjoint_left.mp (s.sep g) m t.2)).2.1 x h

lemma Supply.idle [Nonempty I] (s : Supply D C) (e : Perfect D C X) :
    ∃ g, ∀ i, X (g,i) ∩ C = ∅ := by
  by_contra! h
  have gap (g) : ¬ (D g).M ⊆ X (g, true) ∪ X (g, false) := by
    obtain ⟨i,t⟩ := h g
    obtain ⟨x,m,c⟩ := t
    exact s.has_gap e.1.1 e.2.1 e.2.2 ⟨x,by cases i <;> simp [m],c⟩
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨x,m,n⟩ := Set.not_subset.mp (gap a)
  obtain ⟨⟨g,i⟩,y⟩ := e.1.2 x
  have ne : g ≠ a := by
    rintro rfl
    exact n (by cases i <;> simp [y])
  exact disjoint_left.mp (s.sep a) m
    (s.no_spare e.1 e.2.1 (gap g) i y (fun q ↦ disjoint_left.mp (s.apart ne) q m)).1



lemma Supply.total_common [Fintype I] (p : Partitioned X) (C : Set G) :
    ∑ g, ((X (g,true) ∩ C).ncard + (X (g,false) ∩ C).ncard) = C.ncard := by
  let Y (j) := X j ∩ C
  have f : Feasible Y := fun _ _ _ t u ↦ p.1 t.1 u.1
  have eq : (⋃ j, Y j) = C := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right) ?_
    intro x h
    obtain ⟨j,m⟩ := p.2 x
    exact mem_iUnion.mpr ⟨j,m,h⟩
  exact (total f).trans (congrArg Set.ncard eq)

theorem Supply.exact_cap [Finite I] [Nonempty I] (s : Supply D C) (e : Perfect D C X) :
    C.ncard + 2 ≤ 2 * Nat.card I := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨a,h⟩ := s.idle e
  rw [← Supply.total_common e.1 C,← Finset.sum_erase_add _ _ (Finset.mem_univ a),h,h,
    ncard_empty,Nat.card_eq_fintype_card]
  have c := Finset.sum_le_sum (s := Finset.univ.erase a)
    (fun i _ ↦ Nat.add_le_add (s.at_most_one e i true) (s.at_most_one e i false))
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,
    smul_eq_mul] at c
  have := Fintype.card_pos (α := I)
  omega

end FairMany.PairBlock
