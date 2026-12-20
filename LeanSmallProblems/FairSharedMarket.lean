module

public import LeanSmallProblems.FairSharedPair

/-! Joining two blocks with a single common good. The proof uses only
ordinary EFk, and allows all feasible Pareto comparisons. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G : Type*} {k : ℕ} {P : PairBlock G k}

def Offer (P : PairBlock G k) (X : Bool → Set G) (S : Set G) : Prop :=
  ∃ L : Bool → Set G, Feasible L ∧ (∀ i, L i ⊆ S) ∧
    (∀ i, P.score i (X i) ≤ P.score i (L i)) ∧ ∃ i, P.score i (X i) < P.score i (L i)

lemma offer {i : Bool} {X : Bool → Set G} {S : Set G}
    (h : P.Improves i (X i) (X (!i)) S) : P.Offer X S := by
  obtain ⟨L,R,l,r,d,a,b,gain⟩ := h
  let Z (j : Bool) := if j = i then L else R
  have left : Z i = L := by simp [Z]
  have right : Z (!i) = R := by simp [Z]
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro u v x p q
    by_contra ne
    by_cases e : u = i
    · subst u
      have : v = !i := by simp [Bool.eq_not_iff,Ne.symm ne]
      rw [left] at p
      rw [this,right] at q
      exact disjoint_left.mp d p q
    have f : u = !i := by simp [Bool.eq_not_iff,e]
    have t : v = !u := by simp [Bool.eq_not_iff,Ne.symm ne]
    rw [f,Bool.not_not] at t
    rw [f,right] at p
    rw [t,left] at q
    exact disjoint_left.mp d q p
  · intro j
    unfold Z
    split <;> assumption
  · intro j
    by_cases e : j = i
    · rwa [e,left]
    rwa [show j = !i by simp [Bool.eq_not_iff,e],right]
  rcases gain with x|x
  · exact ⟨i,by rwa [left]⟩
  exact ⟨!i,by rwa [right]⟩

/- A change on a disjoint supply can be coupled to any weak improvement
on the other side. -/
variable {D : Bool → PairBlock G k} {Y : Bool × Bool → Set G}

noncomputable def utility (D : Bool → PairBlock G k) (i : Bool × Bool) := (D i.1).score i.2

lemma combine {g : Bool} {S : Set G}
    (po : Efficient (utility D) Y) (h : (D g).Offer (fun i ↦ Y (g, i)) S)
    {R : Bool → Set G} (feas : Feasible R) (sep : ∀ i, Disjoint S (R i))
    (pay : ∀ i, (D (!g)).score i (Y (!g, i)) ≤ (D (!g)).score i (R i)) : False := by
  obtain ⟨L,f,sub,good,j,better⟩ := h
  let Z (p : Bool × Bool) := if p.1 = g then L p.2 else R p.2
  have a (i) : Z (g, i) = L i := by simp [Z]
  have b (i) : Z (!g, i) = R i := by simp [Z]
  have ok : Feasible Z := by
    rintro ⟨u,i⟩ ⟨v,t⟩ x p q
    by_cases e : u = g
    · rw [e,a] at p
      by_cases c : v = g
      · rw [c,a] at q
        rw [e,c,f p q]
      rw [show v = !g by simp [Bool.eq_not_iff,c],b] at q
      exact False.elim (disjoint_left.mp (sep t) (sub i p) q)
    have left : u = !g := by simp [Bool.eq_not_iff,e]
    rw [left,b] at p
    by_cases c : v = g
    · rw [c,a] at q
      exact False.elim (disjoint_left.mp (sep i) (sub t q) p)
    have right : v = !g := by simp [Bool.eq_not_iff,c]
    rw [right,b] at q
    rw [left,right,feas p q]
  have ge (p) : utility D p (Y p) ≤ utility D p (Z p) := by
    obtain ⟨u,i⟩ := p
    by_cases e : u = g
    · rw [e,a]
      exact good i
    rw [show u = !g by simp [Bool.eq_not_iff,e],b]
    exact pay i
  have := po Z ok ge (g,j)
  rw [a] at this
  exact better.not_ge this

variable [Finite G]

lemma swap_gain {x y : G} {A : Set G} {i : Bool} [DecidableEq G]
    (a : x ∈ P.M) (b : y ∉ P.M) (n : x ∉ A) (p : y ∈ A) (z : P.z ≠ y) :
    P.score i A < P.score i (Equiv.swap x y ⁻¹' A) := by
  apply P.more
  · refine ⟨fun t h ↦ ⟨?_,h.2⟩,?_⟩
    · rw [mem_preimage,Equiv.swap_apply_of_ne_of_ne
        (show t ≠ x from fun e ↦ n (e ▸ h.1)) (show t ≠ y from fun e ↦ b (e ▸ h.2))]
      exact h.1
    intro sub
    exact n (sub (show x ∈ (Equiv.swap x y ⁻¹' A) ∩ P.M from
      ⟨by simpa using p,a⟩)).1
  intro w
  rw [mem_preimage,Equiv.swap_apply_of_ne_of_ne (show P.z ≠ x from fun e ↦ n (e ▸ w)) z]
  exact w

lemma no_cross {g : Bool} (dis : Disjoint (D g).M (D (!g)).M)
    (same : (D g).z = (D (!g)).z) (p : Feasible Y) (po : Efficient (utility D) Y)
    {x : G} {j : Bool} (hx : x ∈ (D g).M) (px : x ∈ Y (!g, j)) (i : Bool) :
    Disjoint (Y (g, i)) (D (!g)).M := by
  classical
  apply disjoint_left.mpr
  intro y py hy
  let Z a := Equiv.swap x y ⁻¹' Y a
  have f : Feasible Z := fun _ _ _ h t ↦ p h t
  have one : utility D (g, i) (Y (g, i)) < utility D (g, i) (Z (g, i)) :=
    swap_gain hx (fun e ↦ disjoint_left.mp dis e hy)
      (fun e ↦ by simpa using congrArg Prod.fst (p e px)) py
      (fun e ↦ (D (!g)).outside ((e.symm.trans same) ▸ hy))
  have pay (a) : utility D a (Y a) ≤ utility D a (Z a) := by
    by_cases e : a = (g, i)
    · subst a; exact one.le
    by_cases c : a = (!g, j)
    · subst a
      have two : (D (!g)).score j (Y (!g, j)) <
          (D (!g)).score j (Equiv.swap y x ⁻¹' Y (!g, j)) :=
        swap_gain hy (fun t ↦ disjoint_left.mp dis hx t)
          (fun t ↦ by simpa using congrArg Prod.fst (p t py)) px
          (fun t ↦ (D g).outside ((same.trans t).symm ▸ hx))
      rw [Equiv.swap_comm] at two
      exact two.le
    have same : Z a = Y a := by
      ext t
      by_cases u : t = x
      · subst t
        simp [Z,show y ∉ Y a from fun w ↦ e (p w py),show x ∉ Y a from fun w ↦ c (p w px)]
      by_cases v : t = y
      · subst t
        simp [Z,show y ∉ Y a from fun w ↦ e (p w py),show x ∉ Y a from fun w ↦ c (p w px)]
      simp [Z,Equiv.swap_apply_of_ne_of_ne u v]
    rw [same]
  exact one.not_ge (po Z f pay _)


/-- Once the common good has a holder, either its block keeps every
private good or the other block does. Both possibilities contradict PO. -/
theorem impossible (dis : ∀ g, Disjoint (D g).M (D (!g)).M)
    (same : ∀ g, (D g).z = (D (!g)).z)
    (cover : ∀ g x, x ∈ (D g).M ∨ x ∈ (D (!g)).M ∨ x = (D g).z)
    (p : Partitioned Y) (po : Efficient (utility D) Y) (fair : EF k (utility D) Y) :
    False := by
  have apart (g i : Bool) : Disjoint (Y (g, i)) (Y (g,!i)) :=
    disjoint_left.mpr fun _ x y ↦ by simpa using congrArg Prod.snd (p.1 x y)
  have low (g i : Bool) : (D g).level i (Y (g, i)) < 5 :=
    (D g).fair_low i (apart g i) (fair (g,!i) (g, i))
  have get (g : Bool) : (D g).Offer (fun i ↦ Y (g, i)) (insert (D g).z (D g).M) :=
    offer (i := true) ((D g).with_token true (apart g true) (low g true) (low g (!true)))
  obtain ⟨⟨g,i⟩,token⟩ := p.2 (D true).z
  have z : (D g).z ∈ Y (g, i) := by
    have eq : (D g).z = (D true).z := by
      by_cases e : g = true
      · rw [e]
      rw [show g = !true by simp [e]]
      exact (same true).symm
    rwa [eq]
  by_cases full : (D g).M ⊆ Y (g, i) ∪ Y (g,!i)
  · apply combine po (get g) (R := fun j ↦ Y (!g, j)) _ _ (fun _ ↦ le_rfl)
    · exact fun _ _ _ x y ↦ congrArg Prod.snd (p.1 x y)
    intro j
    apply disjoint_left.mpr
    intro x h b
    have bad (a) (u : x ∈ Y (g,a)) : False := by
      simpa using congrArg Prod.fst (p.1 u b)
    rcases h with rfl|h
    · exact bad _ z
    exact (full h).elim (bad i) (bad (!i))
  obtain ⟨x,m,h⟩ := not_subset.mp full
  obtain ⟨⟨a,j⟩,px⟩ := p.2 x
  have ne : a ≠ g := by
    intro e
    subst a
    by_cases c : j = i
    · exact h (.inl (c ▸ px))
    rw [show j = !i by simp [Bool.eq_not_iff,c]] at px
    exact h (.inr px)
  rw [show a = !g by simp [Bool.eq_not_iff,ne]] at px
  have sub : Y (g,!i) ⊆ (D g).M := by
    intro y hy
    rcases cover g y with b|b|rfl
    · exact b
    · exact False.elim (disjoint_left.mp (no_cross (dis g) (same g) p.1 po m px (!i)) hy b)
    exact False.elim (disjoint_left.mp (apart g i) z hy)
  have release : (D g).Offer (fun t ↦ Y (g,t)) (D g).M :=
    offer (i := i) ((D g).surrender i (apart g i) full (low g i) (low g (!i)) sub)
  obtain ⟨R,f,s,b,_⟩ := get (!g)
  refine combine po release f (fun t ↦ ?_) b
  apply disjoint_left.mpr
  intro y hy v
  rcases s t v with rfl|u
  · rw [← same g] at hy
    exact (D g).outside hy
  exact disjoint_left.mp (dis g) hy u

end FairMany.PairBlock
