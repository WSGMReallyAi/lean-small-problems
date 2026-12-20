module

public import LeanSmallProblems.FairShieldPool

/-! Serial choice with a shorter first turn. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I]
  {u : I → Set G → R} {L t k q : ℕ}

omit [Finite I] in
lemma choose_best (m : ∀ i, StrictMono (u i)) (i : I) (U : Set G) (room : t ≤ U.ncard) :
    ∃ B ⊆ U, B.ncard = t ∧ (∀ A ⊆ U, A.ncard ≤ t → u i A ≤ u i B) ∧
      ∀ A ⊆ U, A.ncard < t → u i A < u i B := by
  obtain ⟨A,h,c⟩ := exists_subset_card_eq room
  obtain ⟨B,⟨a,b⟩,maxi⟩ := Set.Finite.exists_maximalFor (u i)
    {D | D ⊆ U ∧ D.ncard = t} (toFinite _) ⟨A,h,c⟩
  have best (D : Set G) (p : D ⊆ U) (d : D.ncard = t) : u i D ≤ u i B :=
    le_of_not_gt fun g ↦ g.not_ge (maxi (j := D) ⟨p,d⟩ g.le)
  refine ⟨B,a,b,?_,?_⟩
  · intro D f l
    obtain ⟨C,e,v,w⟩ := exists_subsuperset_card_eq f l room
    exact ((m i).monotone e).trans (best C v w)
  intro D f l
  obtain ⟨C,e,v,w⟩ := exists_subsuperset_card_eq f l.le room
  exact (m i ⟨e,fun p ↦ l.not_ge (w ▸ ncard_le_ncard p : t ≤ D.ncard)⟩).trans_le (best C v w)

lemma serial_stock (m : ∀ i, StrictMono (u i)) (S : Set I) (U : Set G)
    (room : S.ncard * L ≤ U.ncard) :
    ∃ Z : I → Set G, ∃ V ⊆ U, V.ncard + S.ncard * L = U.ncard ∧ Feasible Z ∧
      (∀ i, Z i ⊆ U \ V) ∧ (∀ i ∉ S, Z i = ∅) ∧
      (S.Nonempty → ∃ D ⊆ U \ V, D.ncard = L ∧ ∀ i ∈ S, u i D ≤ u i (Z i)) ∧
      ∀ i ∈ S, (Z i).ncard = L ∧ (∀ A ⊆ V, A.ncard ≤ L → u i A ≤ u i (Z i)) ∧
        ∀ A ⊆ V, A.ncard < L → u i A < u i (Z i) := by
  classical
  induction S, toFinite S using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨fun _ ↦ ∅,U,Subset.rfl,by simp,by simp [Feasible],by simp,by simp,by simp⟩
  | @insert i S hi _ ih =>
    rw [ncard_insert_of_notMem hi,Nat.add_mul,one_mul] at room ⊢
    obtain ⟨B,b,c,h,f⟩ := choose_best m i U (t := L) (by omega)
    obtain ⟨Z,V,v,s,z,p,a,last,d⟩ := ih (U \ B) (by rw [ncard_sdiff b]; omega)
    rw [ncard_sdiff b] at s
    have sub := v.trans sdiff_subset
    refine ⟨fun j ↦ if j = i then B else Z j,V,sub,by omega,?_,?_,?_,?_,?_⟩
    · intro j l g e r
      dsimp only at e r
      split_ifs at e r with ej el
      · exact ej.trans el.symm
      · exact False.elim ((p l r).1.2 e)
      · exact False.elim ((p j e).1.2 r)
      exact z e r
    · intro j g e
      dsimp only at e
      split at e
      · exact ⟨b e,fun o ↦ (v o).2 e⟩
      exact ⟨(p j e).1.1,(p j e).2⟩
    · intro j e
      simp only [mem_insert_iff,not_or] at e
      simp [e.1,a j e.2]
    · intro _
      by_cases n : S.Nonempty
      · obtain ⟨D,r,y,o⟩ := last n
        have f : D ⊆ U := fun _ w ↦ (r w).1.1
        refine ⟨D,fun x g ↦ ⟨f g,(r g).2⟩,y,fun j p ↦ ?_⟩
        by_cases e : j = i
        · subst j; simpa using h D f y.le
        simpa [e] using o j ((mem_insert_iff.mp p).resolve_left e)
      refine ⟨B,fun _ t ↦ ⟨b t,fun g ↦ (v g).2 t⟩,c,fun j p ↦ ?_⟩
      rw [(mem_insert_iff.mp p).resolve_right (fun g ↦ n ⟨j,g⟩)]
      simp
    intro j e
    rcases e with rfl | w
    · simp only [ite_true]
      exact ⟨c,fun A y ↦ h A (y.trans sub),fun A y ↦ f A (y.trans sub)⟩
    simpa [show j ≠ i from fun eq ↦ hi (eq ▸ w)] using d j w

/-- Reserve any designated first bundle. Every other agent protects the
stock, and the penultimate pick protects against all but two agents. -/
theorem reserve_first (m : ∀ i, StrictMono (u i)) {a b : I} (ne : a ≠ b)
    (pos : 0 < L) (ht : 0 < t) {H : Set G} (s : H.ncard = t)
    (room : t + (Nat.card I - 2) * L + L + 1 ≤ Nat.card G) :
    ∃ Z V, Feasible Z ∧ live Z = univ ∧ Z a = H ∧ Z b = V ∧ V ⊆ Hᶜ ∧
      V.ncard + (Nat.card I - 2) * L + t = Nat.card G ∧
      (∀ i ≠ a, ∀ A ⊆ V, A.ncard < L → u i A < u i (Z i)) ∧
      (∀ i ≠ a, ∀ A ⊆ V, A.ncard ≤ L → u i A ≤ u i (Z i)) ∧
      (3 ≤ Nat.card I → ∃ D ⊆ Vᶜ, D ⊆ Hᶜ ∧ D.ncard = L ∧
        ∀ i ≠ a, i ≠ b → u i D ≤ u i (Z i)) := by
  classical
  let S : Set I := ({a,b} : Set I)ᶜ
  have eq : S.ncard = Nat.card I - 2 := by unfold S; rw [ncard_compl,ncard_pair ne]
  obtain ⟨W,V,v,c,w,g,_,last,e⟩ := serial_stock m S Hᶜ (L := L)
    (by rw [eq,ncard_compl,s]; omega)
  rw [eq,ncard_compl,s] at c
  let Z i := if i = a then H else if i = b then V else W i
  have za : Z a = H := by simp [Z]
  have zb : Z b = V := by simp [Z,ne.symm]
  have rest (i) (ia : i ≠ a) (ib : i ≠ b) := e i (by simp [S,ia,ib])
  have strong (i) (ia : i ≠ a) (A : Set G) (p : A ⊆ V) (l : A.ncard < L) :
      u i A < u i (Z i) := by
    by_cases ib : i = b
    · subst i; rw [zb]
      exact m b ⟨p,fun r ↦ by have := ncard_le_ncard r; omega⟩
    simpa [Z,ia,ib] using (rest i ia ib).2.2 A p l
  refine ⟨Z,V,?_,?_,za,zb,v,by omega,strong,?_,?_⟩
  · intro i j x p r
    unfold Z at p r
    have nv : x ∈ V → x ∉ H := fun f ↦ v f
    have nw (l) : x ∈ W l → x ∉ H ∧ x ∉ V := fun f ↦ g l f
    split_ifs at p r <;> grind [Feasible]
  · apply eq_univ_of_forall
    intro i
    change (Z i).Nonempty
    rw [← ncard_pos (toFinite _)]
    by_cases ia : i = a
    · rwa [ia,za,s]
    by_cases ib : i = b
    · rw [ib,zb]; omega
    simpa [Z,ia,ib,(rest i ia ib).1] using pos
  · intro i ia A p l
    by_cases ib : i = b
    · subst i; rw [zb]; exact (m _).monotone p
    simpa [Z,ia,ib] using (rest i ia ib).2.1 A p l
  intro n
  obtain ⟨D,p,y,o⟩ := last ((ncard_pos (toFinite _)).mp (by omega))
  refine ⟨D,fun _ r ↦ (p r).2,fun _ r ↦ (p r).1,y,fun i ia ib ↦ ?_⟩
  simpa [Z,ia,ib] using o i (by simp [S,ia,ib])

/-- Every agent except the first strictly beats every smaller subset
of the final stock. The last one receives that stock itself. -/
theorem serial (m : ∀ i, StrictMono (u i)) {a b : I} (ne : a ≠ b)
    (pos : 0 < L) (ht : 0 < t) (half : L + 1 ≤ 2 * t)
    (room : t + (Nat.card I - 2) * L + L + 1 ≤ Nat.card G) :
    ∃ Z V, Feasible Z ∧ live Z = univ ∧ guards u Z V L ∧
      V.ncard + (Nat.card I - 2) * L + t = Nat.card G ∧ Z b = V ∧
      (∀ i ≠ a, ∀ A ⊆ V, A.ncard < L → u i A < u i (Z i)) ∧
      (∀ A : Set G, A.ncard < t → u a A < u a (Z a)) ∧
      (3 ≤ Nat.card I → ∃ D ⊆ Vᶜ, D.ncard = L ∧ ∀ i ≠ b, ∀ A ⊆ D, ∀ B : Set G,
        A.ncard + B.ncard ≤ L + 1 → u i (Z i) ≤ u i B → u i A ≤ u i B) := by
  classical
  obtain ⟨H,_,s,best,strict⟩ := choose_best m a univ (t := t) (by rw [ncard_univ]; omega)
  obtain ⟨Z,V,z,l,za,zb,_,eq,strong,other,tail⟩ := reserve_first m ne pos ht s room
  have first (A B : Set G) (d : A.ncard + B.ncard ≤ L + 1) (r : u a (Z a) ≤ u a B) :
      u a A ≤ u a B := by
    rw [za] at r
    by_cases z : A.ncard ≤ t
    · exact (best A (subset_univ _) z).trans r
    exact False.elim ((strict B (subset_univ _) (by omega)).not_ge r)
  refine ⟨Z,V,z,l,?_,eq,zb,strong,fun A h ↦ za.symm ▸ strict A (subset_univ _) h,?_⟩
  · intro i A p r B d v
    by_cases ia : i = a
    · subst i; exact first A B d v
    exact (other i ia A p r).trans v
  intro n
  obtain ⟨D,p,_,y,o⟩ := tail n
  refine ⟨D,p,y,fun i ib A r B d uB ↦ ?_⟩
  by_cases ia : i = a
  · subst i; exact first A B d uB
  exact ((m i).monotone r).trans ((o i ia ib).trans uB)

end FairMany.Atlas.Joint
