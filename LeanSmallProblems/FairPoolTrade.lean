module

public import LeanSmallProblems.FairPoolEven

/-! Bounds for moving the common good or keeping it fixed, allowing
arbitrary outside holders of the two groups' private goods. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}
variable [Finite G] [Finite I]

theorem Supply.trade {C : Set G} (d : Supply D C) (p : Partitioned X)
    (po : Efficient (exchangeable D C) X)
    {x : G} {u : Bool} (z : x ∈ X (a, u)) (ne : b ≠ a)
    {L R : Bool → Set G} (l : Feasible L) (r : Feasible R)
    (sep : ∀ i, Disjoint (L i) C) (only : ∀ j, R j ∩ C ⊆ {x})
    (left : ∀ i, (D a).pooled C i (X (a, i)) ≤ (D a).pooled C i (L i))
    (right : ∀ i, (D b).pooled C i (X (b, i)) ≤ (D b).pooled C i (R i))
    (better : ∃ i, (D b).pooled C i (X (b, i)) < (D b).pooled C i (R i)) :
    mass X a + mass X b <
      (L true).ncard + (L false).ncard + ((R true).ncard + (R false).ncard) := by
  classical
  let := Fintype.ofFinite I
  let Y (q : I × Bool) := if q.1 = a then L q.2 else if q.1 = b then R q.2 else X q
  have ya (i) : Y (a, i) = L i := by simp [Y]
  have yb (i) : Y (b, i) = R i := by simp [Y, ne]
  have rest (g i) (ha : g ≠ a) (hb : g ≠ b) : Y (g, i) = X (g, i) := by simp [Y, ha, hb]
  have pay : ∀ j, exchangeable D C j (X j) ≤ exchangeable D C j (Y j) := by
    rintro ⟨g, i⟩
    by_cases e : g = a
    · subst g; rw [ya]; exact left i
    by_cases t : g = b
    · subst g; rw [yb]; exact right i
    rw [rest g i e t]
  let K (i : I × Bool) := (D i.1).M ∪ C
  have keep : CoreMonotone (exchangeable D C) K := by
    intro i A B h n
    have t := ncard_le_ncard (show A ∩ C ⊆ B ∩ C from
      fun _ w ↦ ⟨h ⟨w.1,.inr w.2⟩,w.2⟩)
    exact d.substitutes i A B (fun _ w ↦ h ⟨w.1,.inl w.2⟩) (min_le_min le_rfl t) n
  have loc {g i t} (v : t ∈ Y (g,i)) (m : t ∈ C) :
      (g = b ∧ t = x) ∨ (g ≠ a ∧ g ≠ b ∧ t ∈ X (g,i)) := by
    by_cases h : g = a
    · subst g; rw [ya] at v; exact False.elim (disjoint_left.mp (sep i) v m)
    by_cases n : g = b
    · subst g; rw [yb] at v; exact .inl ⟨rfl,only i ⟨v,m⟩⟩
    exact .inr ⟨h,n,by rwa [← rest _ _ h n]⟩
  have f : Feasible (fun j ↦ Y j ∩ K j) := by
    rintro ⟨g, i⟩ ⟨h, j⟩ t v w
    have eq : g = h := by
      by_contra n
      have m : t ∈ C := by
        by_contra m
        exact disjoint_left.mp (d.apart n) (v.2.resolve_right m) (w.2.resolve_right m)
      rcases loc v.1 m with ⟨v',rfl⟩|⟨ga,_,old⟩ <;>
        rcases loc w.1 m with ⟨w',e⟩|⟨ha,_,past⟩
      · exact n (v'.trans w'.symm)
      · exact ha (congrArg Prod.fst (p.1 past z))
      · exact ga (congrArg Prod.fst (p.1 (e ▸ old) z))
      exact n (congrArg Prod.fst (p.1 old past))
    subst h
    have e := v.1
    have w := w.1
    by_cases ha : g = a
    · subst g; rw [ya] at e w; rw [l e w]
    by_cases hb : g = b
    · subst g; rw [yb] at e w; rw [r e w]
    rw [rest _ _ ha hb] at e w
    exact p.1 e w
  have h := Flow.necessary p po keep (fun j ↦ (D j.1).pooled_strict (d.mark _) j.2) f pay
  have lt : Flow.cost X < Flow.cost Y := by
    apply h.1.lt_of_ne
    intro eq
    obtain ⟨i, t⟩ := better
    have s := h.2 eq (b, i)
    rw [yb] at s
    exact t.not_ge s
  have form (W : I × Bool → Set G) : Flow.cost W = ∑ g, mass W g := by
    rw [Flow.cost, Fintype.sum_prod_type]
    simp [mass, add_comm]
  have outside : ∑ g ∈ (Finset.univ.erase a).erase b, mass X g =
      ∑ g ∈ (Finset.univ.erase a).erase b, mass Y g := by
    apply Finset.sum_congr rfl
    intro g hg
    obtain ⟨hb, ha, _⟩ := (show g ≠ b ∧ g ≠ a ∧ g ∈ Finset.univ by
      simpa only [Finset.mem_erase] using hg)
    simp [mass, rest _ _ ha hb]
  have ba : b ∈ Finset.univ.erase a := by simp [ne]
  rw [form, form, ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ _ ba, ← Finset.sum_erase_add _ _ ba, outside] at lt
  have ma : mass Y a = (L true).ncard + (L false).ncard := by simp [mass, ya]
  have mb : mass Y b = (R true).ncard + (R false).ncard := by simp [mass, yb]
  omega


def retag (P : PairBlock G k) (x : G) (h : x ∉ P.M) : PairBlock G k :=
  { P with z := x, outside := h }

omit [Finite G] [Finite I] in
lemma retag_rank (P : PairBlock G k) {C A : Set G} {x : G} (out : x ∉ P.M)
    (z : P.z ∈ C) (m : x ∈ C) (only : A ∩ C ⊆ {x}) (i : Bool) :
    (P.retag x out).level i A = P.rank C i A := by
  classical
  have iff (S : Set G) (sub : S ⊆ P.M) : S ⊆ P.view C A ↔ S ⊆ A :=
    ⟨P.from_view sub,fun h ↦ h.trans (P.view_sub _ _)⟩
  have tok : (A ∩ C).Nonempty ↔ x ∈ A := by
    refine ⟨?_,fun h ↦ ⟨x,h,m⟩⟩
    rintro ⟨t,h⟩
    exact (mem_singleton_iff.mp (only h)) ▸ h.1
  have eq : insert P.z (P.W i) ⊆ P.view C A ↔ insert x (P.W i) ⊆ A := by
    rw [insert_subset_iff,insert_subset_iff,iff _ (P.sub i),P.view_token z,tok]
  have t : P.T (!i) ⊆ P.view C A ↔ P.T (!i) ⊆ A := iff _ sdiff_subset
  unfold rank level
  refine if_congr t.symm rfl ?_
  refine if_congr (by rw [P.view_count]; rfl) rfl ?_
  refine if_congr eq.symm rfl ?_
  refine if_congr (by
    unfold Middle
    rw [P.view_count]
    exact and_congr (iff _ (P.sub (!i))).symm Iff.rfl) rfl ?_
  exact if_congr (iff _ (P.sub i)).symm rfl rfl

omit [Finite G] [Finite I] in
lemma retag_pay (P : PairBlock G k) {C A : Set G} {x : G} (out : x ∉ P.M)
    (z : P.z ∈ C) (m : x ∈ C) (only : A ∩ C ⊆ {x}) (i : Bool) :
    (P.retag x out).score i A = P.pooled C i A := by
  rw [score,retag_rank P out z m only]; rfl

variable {C : Set G}

noncomputable def take (C : Set G) (X : I × Bool → Set G) (g : I) :=
  used C (X (g, true)) (X (g, false))

omit [Finite I] in
lemma take_size (p : Feasible X) (C : Set G) (g : I) :
    ((X (g, true) ∪ X (g, false)) ∩ C).ncard = take C X g := by
  rw [union_inter_distrib_right,ncard_union_eq
    ((pair_dis p g).mono inter_subset_left inter_subset_left)]
  rfl

omit [Finite I] in
lemma pooled_low (e : Perfect D C X) (g : I) (i : Bool) :
    (D g).rank C i (X (g,i)) < 5 := by
  have d : Disjoint (X (g,i)) (X (g,!i)) :=
    disjoint_left.mpr fun _ h t ↦ by simpa using congrArg Prod.snd (e.1.1 h t)
  exact (D g).fair_cap i d (C := C) ⟨∅,empty_subset _,by simp,
    by rw [sdiff_empty]; exact e.2.2 (g,!i) (g,i)⟩

theorem Supply.trade_bound (s : Supply D C) (e : Perfect D C X)
    (single : take C X a = 1) (empty : take C X b = 0) :
    mass X a + mass X b ≤ 2 * (4 * k + 3) := by
  have ne : b ≠ a := by rintro rfl; omega
  rw [← take_size e.1.1] at single empty
  obtain ⟨x,sx⟩ := ncard_eq_one.mp single
  have hx : x ∈ (X (a, true) ∪ X (a, false)) ∩ C := by rw [sx]; exact mem_singleton _
  have out (i) : x ∉ (D i).M := fun w ↦ disjoint_left.mp (s.sep i) w hx.2
  let F g := (D g).retag x (out g)
  have only (g) (i : Bool) (t : g = a ∨ g = b) : X (g,i) ∩ C ⊆ {x} := by
    have sub : X (g,i) ⊆ X (g, true) ∪ X (g, false) := by
      cases i
      · exact subset_union_right
      exact subset_union_left
    apply (inter_subset_inter sub (Subset.refl C)).trans
    rcases t with rfl|rfl
    · exact sx.subset
    rw [(ncard_eq_zero (toFinite _)).mp empty]; exact empty_subset _
  have cap (g) (i : Bool) (t : g = a ∨ g = b) : (F g).level i (X (g,i)) < 5 := by
    unfold F
    rw [retag_rank _ (out _) (s.mark g) hx.2 (only g i t)]
    exact pooled_low e g i
  obtain ⟨i,z⟩ : ∃ i, x ∈ X (a,i) := hx.1.elim (fun h ↦ ⟨true,h⟩) (fun h ↦ ⟨false,h⟩)
  have gap := s.has_gap e.1.1 e.2.1 e.2.2 (g := a) ⟨x,hx⟩
  have privateB : X (a,!i) ⊆ (D a).M := by
    intro y h
    by_contra o
    have w := (s.no_spare e.1 e.2.1 gap (!i) h o).1
    have yx := mem_singleton_iff.mp (only a (!i) (.inl rfl) ⟨h,w⟩)
    have v := congrArg Prod.snd (e.1.1 (show x ∈ X (a,!i) from yx ▸ h) z)
    simp at v
  have dis : Disjoint (X (a,i)) (X (a,!i)) :=
    disjoint_left.mpr fun _ h t ↦ by simpa using congrArg Prod.snd (e.1.1 h t)
  have miss : ¬ (F a).M ⊆ X (a,i) ∪ X (a,!i) := by
    cases i <;> simpa [union_comm,F,retag] using gap
  have left : (F a).Offer (fun i ↦ X (a,i)) (D a).M :=
    offer (i := i) ((F a).surrender i dis miss (cap a i (.inl rfl))
      (cap a (!i) (.inl rfl)) privateB)
  have right : (F b).Offer (fun i ↦ X (b,i)) (insert x (D b).M) :=
    offer (i := true) ((F b).with_token true (pair_dis e.1.1 b)
      (cap b true (.inr rfl)) (cap b false (.inr rfl)))
  obtain ⟨L,l,m,w,_⟩ := left
  obtain ⟨R,r,n,v,j,t⟩ := right
  have sep (i) := (s.sep a).mono_left (m i)
  have rc (i) : R i ∩ C ⊆ {x} := fun _ h ↦
    (mem_insert_iff.mp (n i h.1)).resolve_right (fun q ↦ disjoint_left.mp (s.sep b) q h.2)
  have eq (g) (A) (u : A ∩ C ⊆ {x}) (i) : (F g).score i A = (D g).pooled C i A :=
    retag_pay _ (out g) (s.mark g) hx.2 u i
  have pl (i) := w i
  have pr (i) := v i
  have lt := s.trade e.1 e.2.1 z ne l r sep rc
    (fun i ↦ by rw [← eq a _ (only a i (.inl rfl)),← eq a _ (by
      rw [disjoint_iff_inter_eq_empty.mp (sep i)]; exact empty_subset _)]; exact pl i)
    (fun i ↦ by rw [← eq b _ (only b i (.inr rfl)),← eq b _ (rc i)]; exact pr i)
    ⟨j,by rw [← eq b _ (only b j (.inr rfl)),← eq b _ (rc j)]; exact t⟩
  have size {T : Set G} {B : Bool → Set G} (h : Feasible B) (o : ∀ i, B i ⊆ T) :
      (B true).ncard + (B false).ncard ≤ T.ncard := by
    rw [← ncard_union_eq (show Disjoint (B true) (B false) from
      disjoint_left.mpr fun _ y z ↦ Bool.false_ne_true (h z y))]
    exact ncard_le_ncard (union_subset (o _) (o _))
  have sl := size l m
  have sr := size r n
  rw [(D a).size] at sl
  rw [ncard_insert_of_notMem (out b),(D b).size] at sr
  omega

end FairMany.PairBlock
