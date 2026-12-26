module

public import LeanSmallProblems.FairMarginMain

/-! Transport a missing payment around arbitrary cycles at arbitrary
personal prices. A second owner may donate part of a package. -/
@[expose] public section
namespace FairMany.Walk
open Set Growing Ceiling Front Raise Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {p q j i : I} {A : Set G} {S D : Set I}
  {w : I → Set G → ℕ} {h b : ℕ}

structure Turn (u : I → Set G → R) (F X : I → Set G) (w : I → Set G → ℕ)
    (D : Set I) (p q : I) (f : I ≃ I) : Prop where
  toRoot : f q = p
  pay : ∀ l, l ≠ q → u l (F l) ≤ u l (X (f l))
  rate : ∀ l, l ≠ q → w l (X (f l)) ≤ w (f l) (X (f l))
  stay : ∀ l ∈ D, p ≠ l → f l = l

section
variable [Fintype I] {f : I ≃ I}

def Best (u : I → Set G → R) (F X : I → Set G) (w : I → Set G → ℕ) :=
  ∀ Y, Feasible Y → Meets u F Y → (∑ l, w l (X l)) ≤ ∑ l, w l (Y l)

lemma Best.one (z : Best u F X w) (y : Feasible Y) (m : Meets u F Y) (q : I)
    (o : ∀ l, l ≠ q → w l (Y l) ≤ w (f l) (X (f l))) :
    w (f q) (X (f q)) ≤ w q (Y q) := by
  classical
  have t := z Y y m
  rw [← Fintype.sum_equiv f (fun l ↦ w (f l) (X (f l)))
      (fun l ↦ w l (X l)) (fun _ ↦ rfl)] at t
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ (fun l ↦ w l (Y l)) (Finset.mem_univ q)] at t
  have v := Finset.sum_le_sum (s := Finset.univ.erase q) (fun l e ↦ o l (Finset.mem_erase.mp e).1)
  omega

lemma Best.two (z : Best u F X w) (y : Feasible Y) (m : Meets u F Y) (e : q ≠ j)
    (o : ∀ l, l ≠ q → l ≠ j → w l (Y l) ≤ w (f l) (X (f l))) :
    w (f q) (X (f q)) + w (f j) (X (f j)) ≤ w q (Y q) + w j (Y j) := by
  classical
  let T := (Finset.univ.erase q).erase j
  have eq (v : I → ℕ) : (∑ l, v l) = v q + (v j + ∑ l ∈ T, v l) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase q by simp [e.symm])]
  have t := z Y y m
  rw [← Fintype.sum_equiv f (fun l ↦ w (f l) (X (f l)))
      (fun l ↦ w l (X l)) (fun _ ↦ rfl),eq,eq] at t
  have v := Finset.sum_le_sum (s := T) (fun l r ↦ o l
    (Finset.mem_erase.mp (Finset.mem_erase.mp r).2).1 (Finset.mem_erase.mp r).1)
  omega

lemma Turn.single (t : Turn u F X w D p q f) (z : Best u F X w) (x : Feasible X)
    (s : A ⊆ X p) (v : u q (F q) ≤ u q A) : w p (X p) ≤ w q A := by
  classical
  let Y (l) := if l = q then A else X (f l)
  have e : Y q = A := by simp [Y]
  have g (l) (d : l ≠ q) : Y l = X (f l) := by simp [Y,d]
  have a (l) : Y l ⊆ X (f l) := by
    by_cases h : l = q
    · rw [h,e,t.toRoot]; exact s
    rw [g l h]
  have y : Feasible Y := fun _ _ _ l r ↦ f.injective (x (a _ l) (a _ r))
  have m : Meets u F Y := by
    intro l
    by_cases d : l = q
    · rwa [d,e]
    rw [g _ d]; exact t.pay l d
  have b := z.one (f := f) y m q (fun l d ↦ by rw [g l d]; exact t.rate l d)
  rwa [e,t.toRoot] at b

variable [Finite G]

lemma Turn.pair (t : Turn u F X w D p q f) (z : Best u F X w) (x : Feasible X)
    (c : Enough u F j b) (d : j ∈ D) (n : p ≠ j) (s : A ⊆ X j)
    (v : u q (F q) ≤ u q A) (stock : A.ncard + b ≤ (X p).ncard + (X j).ncard)
    (cheap : ∀ B, B.ncard = b → w j B ≤ b) :
    w p (X p) + w j (X j) ≤ w q A + b := by
  let Z := X ∘ f
  have r : Z q = X p := congrArg X t.toRoot
  have sj : Z j = X j := congrArg X (t.stay j d n)
  have e : q ≠ j := by intro b; subst j; exact n (t.toRoot.symm.trans (t.stay _ d n))
  have zf : Feasible Z := fun _ _ _ a b ↦ f.injective (x a b)
  have a : A ⊆ Z q ∪ Z j := s.trans (by rw [sj]; exact subset_union_right)
  obtain ⟨Y,y,l,k,g⟩ := split_stock zf e a
  have b' := ncard_sdiff_add_ncard_of_subset a
  rw [← k,ncard_union_eq (disjoint_left.mpr fun _ l p ↦ e (zf l p)),r,sj] at b'
  obtain ⟨B,m,h⟩ := exists_subset_card_eq (show b ≤ (Y j).ncard by omega)
  classical
  let W (l) := if l = j then B else Y l
  have sub (l) : W l ⊆ Y l := by
    by_cases r : l = j
    · simpa [W,r] using m
    simp [W,r]
  have wf : Feasible W := fun _ _ _ l r ↦ y (sub _ l) (sub _ r)
  have wa : W q = A := by simp [W,e,l]
  have wb : W j = B := by simp [W]
  have ws (l) (s : l ≠ q) (v : l ≠ j) : W l = X (f l) := by simp [W,v,g l s v,Z]
  have wo (l) (s : l ≠ j) : u l (F l) ≤ u l (W l) := by
    by_cases r : l = q
    · rwa [r,wa]
    rw [ws l r s]; exact t.pay l r
  have wm : Meets u F W := by
    intro l
    by_cases e : l = j
    · rw [e,wb]; exact c B h ⟨W,wf,wb.ge,wo⟩
    exact wo l e
  have a' := z.two (f := f) wf wm e (fun l a b ↦ by rw [ws l a b]; exact t.rate l a)
  rw [wa,wb,t.toRoot,t.stay j d n] at a'
  exact a'.trans (Nat.add_le_add_left (cheap B h) _)

end

end FairMany.Walk
