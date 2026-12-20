module

public import LeanSmallProblems.FairFlowMarket

/-! Bounds for moving the common good or keeping it fixed, allowing
arbitrary outside holders of the two groups' private goods. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}
variable [Finite G] [Finite I]

theorem exchange_of_unique
    (unique : ∀ ⦃x i j⦄, x ∈ core D i → x ∈ core D j → i.1 ≠ j.1 → x = (D i.1).z)
    (label : (D b).z = (D a).z) (p : Partitioned X) (po : Efficient (market D) X)
    {side : Bool} (z : (D a).z ∈ X (a, side)) (ne : b ≠ a)
    {L R : Bool → Set G} (l : Feasible L) (r : Feasible R)
    (sep : ∀ i j, (D a).z ∈ L i → (D a).z ∉ R j)
    (left : ∀ i, (D a).score i (X (a, i)) ≤ (D a).score i (L i))
    (right : ∀ i, (D b).score i (X (b, i)) ≤ (D b).score i (R i))
    (better : ∃ i, (D b).score i (X (b, i)) < (D b).score i (R i)) :
    mass X a + mass X b <
      (L true).ncard + (L false).ncard + ((R true).ncard + (R false).ncard) := by
  classical
  let := Fintype.ofFinite I
  let Y (q : I × Bool) := if q.1 = a then L q.2 else if q.1 = b then R q.2 else X q
  have ya (i) : Y (a, i) = L i := by simp [Y]
  have yb (i) : Y (b, i) = R i := by simp [Y, ne]
  have rest (g i) (ha : g ≠ a) (hb : g ≠ b) : Y (g, i) = X (g, i) := by simp [Y, ha, hb]
  have pay : ∀ j, market D j (X j) ≤ market D j (Y j) := by
    rintro ⟨g, i⟩
    by_cases e : g = a
    · subst g; rw [ya]; exact left i
    by_cases t : g = b
    · subst g; rw [yb]; exact right i
    rw [rest g i e t]
  have holder {g i} (h : (D a).z ∈ Y (g, i)) : g = a ∨ g = b := by
    by_contra! e
    rw [rest _ _ e.1 e.2] at h
    exact e.1 (congrArg Prod.fst (p.1 h z))
  have same {g h i j} (x : (D a).z ∈ Y (g, i)) (y : (D a).z ∈ Y (h, j)) : g = h := by
    rcases holder x with rfl|rfl <;> rcases holder y with e|e
    · exact e.symm
    · subst h; rw [ya] at x; rw [yb] at y; exact False.elim (sep i j x y)
    · subst h; rw [yb] at x; rw [ya] at y; exact False.elim (sep j i y x)
    exact e.symm
  have f : Feasible (fun j ↦ Y j ∩ core D j) := by
    rintro ⟨g, i⟩ ⟨h, j⟩ x u v
    have eq : g = h := by
      by_contra n
      have t : x = (D a).z := by
        by_cases e : g = a ∨ g = b
        · exact (unique u.2 v.2 n).trans (by
            change (D g).z = _; rcases e with rfl|rfl <;> trivial)
        by_cases w : h = a ∨ h = b
        · exact (unique v.2 u.2 (Ne.symm n)).trans (by
            change (D h).z = _; rcases w with rfl|rfl <;> trivial)
        have old (t : I) (l : Bool) (o : ¬(t = a ∨ t = b)) : Y (t,l) = X (t,l) :=
          rest t l (fun m ↦ o (.inl m)) (fun m ↦ o (.inr m))
        exact False.elim (n (congrArg Prod.fst
          (p.1 ((old g i e).subset u.1) ((old h j w).subset v.1))))
      exact n (same (t ▸ u.1) (t ▸ v.1))
    subst h
    have e := u.1
    have w := v.1
    by_cases ha : g = a
    · subst g; rw [ya] at e w; rw [l e w]
    by_cases hb : g = b
    · subst g; rw [yb] at e w; rw [r e w]
    rw [rest _ _ ha hb] at e w
    exact p.1 e w
  have h := Flow.necessary p po responds (fun j ↦ (D j.1).strict j.2) f pay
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


theorem Family.exchange (d : Family D) (p : Partitioned X) (po : Efficient (market D) X)
    (z : (D a).z ∈ X (a, true)) (ne : b ≠ a)
    {L R : Bool → Set G} (l : Feasible L) (r : Feasible R)
    (sep : ∀ i j, (D a).z ∈ L i → (D a).z ∉ R j)
    (left : ∀ i, (D a).score i (X (a, i)) ≤ (D a).score i (L i))
    (right : ∀ i, (D b).score i (X (b, i)) ≤ (D b).score i (R i))
    (better : ∃ i, (D b).score i (X (b, i)) < (D b).score i (R i)) :
    mass X a + mass X b <
      (L true).ncard + (L false).ncard + ((R true).ncard + (R false).ncard) :=
  exchange_of_unique (fun _ _ _ ↦ d.core_unique) (d.common b a) p po z ne l r sep left right better

theorem Family.limit (d : Family D) (w : Weak D X) (z : (D a).z ∈ X (a, true))
    (ne : b ≠ a) {S : Set G}
    (o : (D b).Offer (fun i ↦ X (b, i)) S) :
    mass X a + mass X b < 4*k+3 + S.ncard ∧
    ((D b).z ∉ S → mass X b < S.ncard) := by
  obtain ⟨p, po, fair⟩ := w
  obtain ⟨R, r, sub, right, better⟩ := o
  have size {T : Set G} {B : Bool → Set G} (h : Feasible B) (m : ∀ i, B i ⊆ T) :
      (B true).ncard + (B false).ncard ≤ T.ncard := by
    rw [← ncard_union_eq (show Disjoint (B true) (B false) from
      disjoint_left.mpr fun _ x y ↦ Bool.false_ne_true (h y x))]
    exact ncard_le_ncard (union_subset (m _) (m _))
  have sr := size r sub
  constructor
  · have miss := must_lose p po fair z
    have no : X (a, false) ⊆ (D a).M := by
      intro x hx
      exact (mem_insert_iff.mp (d.no_transit p po miss false hx)).resolve_left
        fun e ↦ Bool.false_ne_true (congrArg Prod.snd (p.1 hx (e.symm ▸ z)))
    have pair := pair_dis p.1 a
    have give : (D a).Offer (fun i ↦ X (a, i)) (D a).M :=
      offer (i := true) ((D a).surrender true pair miss
        ((D a).fair_low true pair (fair (a, false) (a, true)))
        ((D a).fair_low false pair.symm (fair (a, true) (a, false))) no)
    obtain ⟨L, l, m, left, _⟩ := give
    have sl := size l m
    rw [(D a).size] at sl
    exact (d.exchange p po z ne l r
      (fun i _ h ↦ False.elim ((D a).outside (m i h))) left right better).trans_le
        (Nat.add_le_add sl sr)
  intro nz
  have keep : Feasible (fun i ↦ X (a, i)) :=
    fun _ _ _ x y ↦ congrArg Prod.snd (p.1 x y)
  have lt := d.exchange p po z ne keep r (fun _ j _ v ↦
    nz ((d.common a b) ▸ sub j v)) (fun _ ↦ le_rfl) right better
  change mass X a + mass X b < mass X a + _ at lt
  omega

theorem Family.pair_bound (d : Family D) (w : Weak D X)
    (z : (D a).z ∈ X (a, true)) (ne : b ≠ a) :
    mass X a + mass X b ≤ 2*(4*k+3) := by
  have h := (d.limit w z ne (can_get w.1.1 w.2.2 b)).1
  rw [ncard_insert_of_notMem (D b).outside, (D b).size] at h
  omega

end FairMany.PairBlock
