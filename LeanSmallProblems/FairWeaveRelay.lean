module

public import LeanSmallProblems.FairWeaveFamily

/-! Two different guarantees on the minimum number of goods.
The second participant chooses before the remaining participants. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k d t L p : ℕ}

lemma two_first (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (pos : 0 < L) {a b : I} (ne : a ≠ b) {H : Set G} (s : 0 < H.ncard)
    (room : H.ncard + (Nat.card I - 2) * L + L + 1 ≤ Nat.card G) :
    ∃ Z V, Feasible Z ∧ live Z = univ ∧ Z a = H ∧
      V.ncard + (Nat.card I - 2) * L + H.ncard = Nat.card G ∧
      (∀ A ⊆ Hᶜ, A.ncard < L → u b A < u b (Z b)) ∧
      (∀ i ≠ a, ∀ A ⊆ V, A.ncard < L → u i A < u i (Z i)) ∧
      (∀ i ≠ a, ∀ A ⊆ V, A.ncard ≤ L → u i A ≤ u i (Z i)) := by
  classical
  have e : (Nat.card I - 2) * L = (Nat.card I - 3) * L + L := by
    rw [show Nat.card I - 2 = Nat.card I - 3 + 1 by omega,Nat.add_mul,one_mul]
  obtain ⟨c,off⟩ := (ncard_pos (toFinite _)).mp
    (show 0 < ({a,b} : Set I)ᶜ.ncard by rw [ncard_compl,ncard_pair ne]; omega)
  have ca : c ≠ a := fun f ↦ off (by simp [f])
  have cb : c ≠ b := fun f ↦ off (by simp [f])
  obtain ⟨B,h,y,best,strict⟩ := choose_best m b Hᶜ (t := L) (by rw [ncard_compl]; omega)
  have dis : Disjoint H B := disjoint_left.mpr fun _ r q ↦ h q r
  let S := ({a,b,c} : Set I)ᶜ
  have eq : S.ncard = Nat.card I - 3 := by
    unfold S
    rw [ncard_compl,ncard_insert_of_notMem (by simp [ne,ca.symm]),ncard_pair cb.symm]
  obtain ⟨W,V,v,x,w,g,_,_,safe⟩ := serial_stock m S (H ∪ B)ᶜ (L := L)
    (by rw [eq,ncard_compl,ncard_union_eq dis]; omega)
  rw [eq,ncard_compl,ncard_union_eq dis] at x
  let Z i := if i = a then H else if i = b then B else if i = c then V else W i
  have za : Z a = H := by simp [Z]
  have zb : Z b = B := by simp [Z,ne.symm]
  have zc : Z c = V := by simp [Z,ca,cb]
  have rest (i) (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) := safe i (by simp [S,ia,ib,ic])
  refine ⟨Z,V,?_,?_,za,by omega,by rw [zb]; exact strict,?_,?_⟩
  · intro i j z f r
    have sep : z ∈ H → z ∉ B := fun h' b' ↦ h b' h'
    have q : z ∈ V → z ∉ H ∧ z ∉ B := fun t ↦ not_or.mp (v t)
    have l (i) : z ∈ W i → (z ∉ H ∧ z ∉ B) ∧ z ∉ V := fun t ↦
      ⟨not_or.mp (g i t).1,(g i t).2⟩
    unfold Z at f r
    split_ifs at f r <;> grind [Feasible]
  · apply eq_univ_of_forall
    intro i
    change (Z i).Nonempty
    rw [← ncard_pos (toFinite _)]
    by_cases ia : i = a
    · rwa [ia,za]
    by_cases ib : i = b
    · rwa [ib,zb,y]
    by_cases ic : i = c
    · rw [ic,zc]; omega
    simpa [Z,ia,ib,ic,(rest i ia ib ic).1] using pos
  · intro i ia A f r
    by_cases ib : i = b
    · rw [ib,zb]; exact strict A (fun _ p q ↦ v (f p) (.inl q)) r
    by_cases ic : i = c
    · rw [ic,zc]
      exact m c ⟨f,fun p ↦ by have := ncard_le_ncard p; omega⟩
    simpa [Z,ia,ib,ic] using (rest i ia ib ic).2.2 A f r
  intro i ia A f r
  by_cases ib : i = b
  · rw [ib,zb]; exact best A (fun _ p q ↦ v (f p) (.inl q)) r
  by_cases ic : i = c
  · rw [ic,zc]; exact (m c).monotone f
  simpa [Z,ia,ib,ic] using (rest i ia ib ic).2.1 A f r

theorem relay_avoiding (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d)
    (pay : d + 2 ≤ t + L) (pl : p < L) (side : d + 1 ≤ p + L)
    (wide : d + 3 ≤ 2 * L)
    {a b : I} (ne : a ≠ b) {H B : Set G} (hi : high u a H t)
    (dis : Disjoint H B) (card : B.ncard = p)
    (best : ∀ A : Set G, A.ncard ≤ p → u b A ≤ u b B)
    {E : Set G}
    (strict : ∀ D ⊆ Eᶜ, D.ncard + t ≤ d + 1 → u a D < u a H)
    (cost : H.ncard + (Nat.card I - 2) * L ≤ k + (Nat.card I - 2))
    (saving : H.ncard + E.ncard + (Nat.card I - 2) * L ≤ k + (Nat.card I - 1))
    (le : L ≤ d + 1) : solved u k := by
  classical
  have s : t < H.ncard := lt_of_not_ge fun h ↦ (hi H h).false
  obtain ⟨Z,V,z,l,za,x,first,strong,safe⟩ := two_first m n (L := L) (by omega) ne
    (H := H) (by omega) (by omega)
  obtain ⟨Y,y,e,uY,g⟩ := extend_face m z ⟨a,by rw [l]; trivial⟩
  have full := uY.trans l
  have ap := g a
  rw [za] at ap
  have small : t < (Y a).ncard := lt_of_not_ge fun h ↦ (hi _ h).not_ge ap
  have next : p < (Y b).ncard := by
    by_contra! r
    exact (first B (fun _ f q ↦ disjoint_left.mp dis q f) (by omega)).not_ge
      ((g b).trans (best _ r))
  refine ⟨Y,y,e,fun j ↦ ?_⟩
  by_cases big : (Y j).ncard ≤ k
  · exact ⟨_,Subset.rfl,big,fun i ↦ (m i).monotone (by simp)⟩
  let U := if j = a ∨ (Y j).ncard ≤ k + t then V else V \ E
  have q : U ⊆ V := by
    unfold U; split
    · exact Subset.rfl
    exact sdiff_subset
  have bound (i) (c : Y i ⊆ U) : (if i = a then t + 1 else L) ≤ (Y i).ncard := by
    split
    · subst i; omega
    rename_i ne'
    exact le_of_not_gt fun h ↦ (strong i ne' _ (c.trans q) h).not_ge (g i)
  have one : {i ∈ ({j} : Set I)ᶜ | Y i ⊆ U}.ncard ≤ 1 := by
    apply ncard_le_one_iff_subsingleton.mpr
    intro i f o h
    by_contra diff
    have r := triple_size y.1 full (q := k + d) (by omega) (show i ≠ j from f.1)
      diff (show j ≠ o from Ne.symm h.1)
    have s₁ := bound i f.2
    have s₂ := bound o h.2
    split_ifs at s₁ s₂ <;> first | omega | grind
  have room : (Y j).ncard - k ≤ (Y j ∩ U).ncard := by
    by_cases cases : j = a ∨ (Y j).ncard ≤ k + t
    · have eq : U = V := ite_eq_left cases
      exact stock_room y.1 j {j}ᶜ (by simp) one (k := k)
        (by rw [ncard_compl,ncard_singleton,eq]; omega)
    have eq : U = V \ E := ite_eq_right cases
    have slack : V.ncard ≤ U.ncard + E.ncard := by rw [eq]; exact ncard_le_ncard_sdiff_add_ncard V E
    obtain ⟨ja,z'⟩ := not_or.mp cases
    have none : {i ∈ ({j} : Set I)ᶜ | Y i ⊆ U} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i f
      have bnd := pair_size y.1 full (q := k + d) (by omega) (show i ≠ j from f.1)
      have w := bound i f.2
      by_cases ia : i = a
      · subst i
        have out : Y a ⊆ Eᶜ := fun _ h ↦ (show Y a ⊆ V \ E from eq ▸ f.2) h |>.2
        exact (strict _ out (by omega)).not_ge ap
      rw [ite_eq_right ia] at w
      omega
    have neU : {i ∈ ({j} : Set I)ᶜ | Y i ⊆ U}.ncard = 0 := by rw [none,ncard_empty]
    exact stock_count y.1 j {j}ᶜ (by simp) neU.le
      (by rw [ncard_compl,ncard_singleton]; omega)
  obtain ⟨D,f,r⟩ := exists_subset_card_eq room
  have sub := f.trans inter_subset_left
  refine ⟨Y j \ D,sdiff_subset,by rw [ncard_sdiff sub,r]; omega,fun i ↦ ?_⟩
  apply ((m i).monotone (show Y j \ (Y j \ D) ⊆ D by grind)).trans
  by_cases ja : j = a
  · subst j
    by_cases ia : i = a
    · subst i; exact (m a).monotone sub
    have := pair_size y.1 full (q := k + d) (by omega) ne
    exact (safe i ia D ((f.trans inter_subset_right).trans q) (by omega)).trans (g i)
  have := pair_size y.1 full (q := k + d) (by omega) ja
  by_cases ia : i = a
  · subst i
    by_cases short : (Y j).ncard ≤ k + t
    · exact (hi D (by omega)).le.trans ap
    have eq : U = V \ E := ite_eq_right (not_or.mpr ⟨ja,short⟩)
    have out : D ⊆ Eᶜ := fun _ h ↦ (show D ⊆ V \ E from eq ▸ f.trans inter_subset_right) h |>.2
    exact (strict D out (by omega)).le.trans ap
  exact (safe i ia D ((f.trans inter_subset_right).trans q) (by omega)).trans (g i)

end FairMany.Weave
