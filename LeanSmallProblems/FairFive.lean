module

public import LeanSmallProblems.FairMany

/-! Three agents and five goods. Each bundle admits one deletion for all observers. -/

@[expose] public section

namespace FairMany
open Set

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {i j k : I} {a b : G}

private def Solved (u : I → Set G → R) : Prop :=
  ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF 1 u X

private structure Three (i j k : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  all : ∀ l, l = i ∨ l = j ∨ l = k

private lemma others (hn : Nat.card I = 3) (i : I) : ∃ j k, Three i j k := by
  have h : ({i}ᶜ : Set I).ncard = 2 := by rw [ncard_compl, hn, ncard_singleton]
  obtain ⟨j,k,hjk,e⟩ := ncard_eq_two.mp h
  have iff (l : I) : l ≠ i ↔ l = j ∨ l = k := by
    simpa using (Set.ext_iff.mp e l)
  refine ⟨j,k,((iff j).mpr (.inl rfl)).symm, ((iff k).mpr (.inr rfl)).symm, hjk, ?_⟩
  intro l
  exact or_iff_not_imp_left.mpr (iff l).mp

/-- Starting thresholds eliminate singletons outside H. When two different
singletons are possible, both owners must accept a common remainder. -/
private lemma finish (hn : Nat.card I = 3) (hm : Nat.card G = 5)
    (hu : ∀ l, StrictMono (u l)) {Z : I → Set G} (hz : Feasible Z)
    {H : Set G} (hc : H.ncard = 2) (e : G)
    (cheap : ∀ l x, x ∉ H → u l {x} < u l (Z l))
    (two : ∀ l m, l ≠ m → ∀ x y, x ≠ y →
      u l (Z l) ≤ u l {x} → u m (Z m) ≤ u m {y} → u l (Hᶜ \ {e}) ≤ u l {x}) :
    Solved u := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  obtain ⟨X,hx,ha,hp,hv⟩ := extend hu hz
  have low (l x) (h : x ∉ H) := (cheap l x h).trans_le (hv l)
  have outside : Hᶜ.Nonempty := (ncard_pos (by toFinite_tac)).mp (by rw [ncard_compl,hc,hm]; omega)
  have ne (l) : (X l).Nonempty := by
    obtain ⟨x,h⟩ := outside
    by_contra he
    have ht := low l x h
    rw [not_nonempty_iff_eq_empty.mp he] at ht
    exact ht.not_ge ((hu l).monotone (empty_subset _))
  have single (l x) (h : X l = {x}) : x ∈ H := by
    by_contra hn'
    have := low l x hn'
    rw [h] at this
    exact lt_irrefl _ this
  refine ⟨X,hx,ha,hp,fun t ↦ ?_⟩
  obtain ⟨l,m,o⟩ := others hn t
  by_cases ht : 2 < (X t).ncard
  · obtain ⟨_,r,hr,hs⟩ := large hx ne (by omega : Nat.card G ≤ Nat.card I + 2) ht
    have hl := hs l o.ij.symm
    have hm' := hs m o.ik.symm
    have he : H = {r l,r m} := by
      apply Eq.symm
      apply eq_of_subset_of_ncard_le (insert_subset (single l _ hl)
        (singleton_subset_iff.mpr (single m _ hm')))
      rw [hc,ncard_pair (hr.ne o.jk)]
    have sub : X t ⊆ Hᶜ := by
      rw [he]
      intro x h
      rintro (rfl | h')
      · exact o.ij (hx h (by rw [hl]; simp))
      · have : x = r m := h'
        subst x
        exact o.ik (hx h (by rw [hm']; simp))
    refine ⟨X t ∩ {e}, inter_subset_left, ?_, fun p ↦ ?_⟩
    · exact (ncard_le_ncard inter_subset_right).trans (by simp)
    have le := (hu p).monotone (show X t \ (X t ∩ {e}) ⊆ Hᶜ \ {e} by grind)
    have vl := hv l
    have vm := hv m
    rw [hl] at vl
    rw [hm'] at vm
    rcases o.all p with rfl | rfl | rfl
    · exact (hu _).monotone sdiff_subset
    · rw [hl]; exact le.trans (two _ _ o.jk _ _ (hr.ne o.jk) vl vm)
    · rw [hm']; exact le.trans (two _ _ o.jk.symm _ _ (hr.ne o.jk.symm) vm vl)
  by_cases hs : (X t).ncard ≤ 1
  · refine ⟨X t, Subset.rfl, hs, fun p ↦ ?_⟩
    rw [sdiff_self]
    exact (hu p).monotone (empty_subset _)
  have out : ¬ X t ⊆ H := by
    intro h
    have eq := eq_of_subset_of_ncard_le h (by omega)
    have big (p) (hpt : p ≠ t) : 2 ≤ (X p).ncard := by
      have := (ncard_pos (by toFinite_tac)).mpr (ne p)
      by_contra! hsmall
      obtain ⟨x,he⟩ := ncard_eq_one.mp (by omega : (X p).ncard = 1)
      exact hpt (hx (by rw [he]; simp : x ∈ X p) (eq.symm ▸ single p x he))
    have hd : Disjoint (X l) (X m) := disjoint_left.mpr fun _ h₁ h₂ ↦ o.jk (hx h₁ h₂)
    have sub : X l ∪ X m ⊆ (X t)ᶜ := by
      rintro x (h' | h') h''
      · exact o.ij (hx h'' h')
      · exact o.ik (hx h'' h')
    have hl := ncard_le_ncard sub
    rw [ncard_union_eq hd,ncard_compl,hm] at hl
    have := big l o.ij.symm
    have := big m o.ik.symm
    omega
  rw [Set.not_subset] at out
  obtain ⟨x,hx',ho⟩ := out
  refine ⟨X t \ {x}, sdiff_subset, ?_, fun p ↦ ?_⟩
  · rw [ncard_sdiff_singleton_of_mem hx']; omega
  · exact ((hu p).monotone (show X t \ (X t \ {x}) ⊆ {x} by grind)).trans (low p x ho).le


omit [Finite I] [Finite G] in
private lemma pack (o : Three i j k) (A B C : Set G)
    (hab : ∀ x ∈ A, x ∉ B) (hac : ∀ x ∈ A, x ∉ C) (hbc : ∀ x ∈ B, x ∉ C) :
    ∃ Z, Feasible Z ∧ Z i = A ∧ Z j = B ∧ Z k = C := by
  classical
  obtain ⟨hij,hik,hjk,ho⟩ := o
  let Z := fun l ↦ if l = i then A else if l = j then B else C
  refine ⟨Z, ?_, by simp [Z], by simp [Z,hij.symm], by simp [Z,hik.symm,hjk.symm]⟩
  intro p q x hp hq
  have := ho p
  have := ho q
  simp only [Z] at hp hq
  split_ifs at hp hq <;> grind

private lemma rich (hn : Nat.card I = 3) (hm : Nat.card G = 5)
    (hu : ∀ l, StrictMono (u l)) (o : Three i j k) {Z : I → Set G} (hz : Feasible Z)
    (hi : ∀ x, u i {x} ≤ u i (Z i)) (hj : ∀ x, u j {x} < u j (Z j))
    (hk : ∀ x, u k {x} < u k (Z k)) : Solved u := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨X,hx,ha,hp,hv⟩ := extend hu hz
  have hle (l x) : u l {x} ≤ u l (X l) := by
    apply le_trans _ (hv l)
    rcases o.all l with rfl | rfl | rfl
    · exact hi x
    · exact (hj x).le
    · exact (hk x).le
  have hne (l) : (X l).Nonempty := by
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card G)).1
    by_contra he
    have ht := hle l x
    rw [not_nonempty_iff_eq_empty.mp he] at ht
    exact (hu l empty_ssubset_singleton).not_ge ht
  refine ⟨X,hx,ha,hp,fun t ↦ ?_⟩
  have hb : (X t).ncard ≤ 2 := by
    by_contra! ht
    obtain ⟨_,r,_,hs⟩ := large hx hne (by omega : Nat.card G ≤ Nat.card I + 2) ht
    have bad (l) (hl : ∀ x, u l {x} < u l (Z l)) (h : l ≠ t) : False := by
      have := hv l
      rw [hs l h] at this
      exact (hl _).not_ge this
    by_cases h : j = t
    · subst t; exact bad k hk o.jk.symm
    · exact bad j hj h
  obtain ⟨x,h⟩ := hne t
  refine ⟨X t \ {x},sdiff_subset,?_,fun p ↦ ?_⟩
  · rw [ncard_sdiff_singleton_of_mem h]; omega
  · exact ((hu p).monotone (show X t \ (X t \ {x}) ⊆ {x} by grind)).trans (hle p x)

private def Best (u : I → Set G → R) (i : I) (a : G) := ∀ x, u i {x} ≤ u i {a}

omit [Finite I] in
private lemma favorite (u : I → Set G → R) (i : I) (P : Set G) (hp : P.Nonempty) :
    ∃ a ∈ P, ∀ x ∈ P, u i {x} ≤ u i {a} := by
  obtain ⟨a,ha,h⟩ := Set.Finite.exists_maximalFor (fun x ↦ u i {x}) P (by toFinite_tac) hp
  exact ⟨a,ha,fun x hx ↦ le_of_not_gt fun ht ↦ ht.not_ge (h hx ht.le)⟩

private lemma triple (hn : Nat.card I = 3) (hm : Nat.card G = 5)
    (hu : ∀ l, StrictMono (u l)) (o : Three i j k) {c : G}
    (hi : Best u i a) (hj : Best u j b) (hk : Best u k c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Solved u := by
  have h : ({a,b,c}ᶜ : Set G).ncard = 2 := by
    rw [ncard_compl, hm, ncard_insert_of_notMem (by simp [hab,hac]), ncard_pair hbc]
  obtain ⟨x,y,hxy,he⟩ := ncard_eq_two.mp h
  have hx : x ∉ ({a,b,c} : Set G) := show x ∈ ({a,b,c}ᶜ : Set G) by rw [he]; simp
  have hy : y ∉ ({a,b,c} : Set G) := show y ∈ ({a,b,c}ᶜ : Set G) by rw [he]; simp
  obtain ⟨Z,hz,zi,zj,zk⟩ := pack o {a} {x,b} {y,c} (by grind) (by grind) (by grind)
  apply rich hn hm hu o hz
  · rw [zi]; exact hi
  · rw [zj]; exact fun z ↦ (hj z).trans_lt (hu j (ssubset_insert (by grind)))
  · rw [zk]; exact fun z ↦ (hk z).trans_lt (hu k (ssubset_insert (by grind)))


/-- Reserve the same two residual goods for either j or k. Whoever receives
them gets a strict improvement over every singleton in the residual set. -/
private lemma plan (hn : Nat.card I = 3) (hm : Nat.card G = 5)
    (hu : ∀ l, StrictMono (u l)) (o : Three i j k)
    (hab : a ≠ b) (hi : Best u i a)
    (hj : ∀ x, x ≠ a → u j {x} ≤ u j {b})
    (hs : ∀ x, x ∉ ({a,b} : Set G) → u i {x} < u i {a})
    (alt : u i {b} < u i {a} ∨ (Best u j b ∧ Best u k b)) : Solved u := by
  let H : Set G := {a,b}
  let P := Hᶜ
  have hc : H.ncard = 2 := ncard_pair hab
  have ht : P.ncard = 3 := by unfold P; rw [ncard_compl,hc,hm]
  have hp : P.Nonempty := (ncard_pos (by toFinite_tac)).mp (by omega)
  obtain ⟨c,hc',h₁⟩ := favorite u j P hp
  obtain ⟨d,hd,h₂⟩ := favorite u k P hp
  have hex : ¬ P ⊆ {c,d} := by
    intro h
    have he := ncard_le_ncard h
    by_cases hcd : c = d
    · subst d; simp [ht] at he
    · rw [ncard_pair hcd,ht] at he; omega
  rw [Set.not_subset] at hex
  obtain ⟨e,he,he'⟩ := hex
  let Q := P \ {e}
  have hq : Q.ncard = 2 := by unfold Q; rw [ncard_sdiff_singleton_of_mem he,ht]
  have lj (x) (h : x ∉ H) : u j {x} < u j Q := by
    apply (h₁ x h).trans_lt
    apply hu j
    have hsub : {c} ⊆ Q := singleton_subset_iff.mpr ⟨hc',by grind⟩
    exact ⟨hsub, fun h' ↦ by have := ncard_le_ncard h'; rw [ncard_singleton,hq] at this; omega⟩
  have lk (x) (h : x ∉ H) : u k {x} < u k Q := by
    apply (h₂ x h).trans_lt
    apply hu k
    have hsub : {d} ⊆ Q := singleton_subset_iff.mpr ⟨hd,by grind⟩
    exact ⟨hsub, fun h' ↦ by have := ncard_le_ncard h'; rw [ncard_singleton,hq] at this; omega⟩
  have ea : e ≠ a := fun h ↦ he (by rw [h]; simp [H])
  have eb : e ≠ b := fun h ↦ he (by rw [h]; simp [H])
  have qa : a ∉ Q := fun h ↦ h.1 (by simp [H])
  have qb : b ∉ Q := fun h ↦ h.1 (by simp [H])
  have qe : e ∉ Q := fun h ↦ h.2 rfl
  rcases le_or_gt (u k Q) (u k {b}) with h | h
  · obtain ⟨Z,hz,zi,zj,zk⟩ := pack o {e,a} Q {b} (by grind) (by grind) (by grind)
    have li (x) : u i {x} < u i (Z i) := by
      rw [zi]; exact (hi x).trans_lt (hu i (ssubset_insert ea))
    apply finish hn hm hu hz hc e
    · intro l x hx
      rcases o.all l with rfl | rfl | rfl
      · exact li x
      · rw [zj]; exact lj x hx
      · rw [zk]; exact (lk x hx).trans_le h
    · intro l m _ x y _ hl _
      change u l Q ≤ _
      rcases o.all l with rfl | rfl | rfl
      · exact False.elim ((li x).not_ge hl)
      · rwa [zj] at hl
      · rw [zk] at hl; exact h.trans hl
  · obtain ⟨Z,hz,zi,zj,zk⟩ := pack o {a} {e,b} Q (by grind) (by grind) (by grind)
    have better : u j {b} < u j (Z j) := by
      rw [zj]; exact hu j (ssubset_insert eb)
    rcases alt with ha | ⟨bj,bk⟩
    · have strict (l x) (hx : x ≠ a) : u l {x} < u l (Z l) := by
        rcases o.all l with rfl | rfl | rfl
        · rw [zi]
          by_cases hxb : x = b
          · rwa [hxb]
          · exact hs x (by simp [hx,hxb])
        · exact (hj x hx).trans_lt better
        · rw [zk]
          by_cases hxb : x = b
          · rwa [hxb]
          · exact lk x (by simp [H,hx,hxb])
      apply finish hn hm hu hz hc e
      · exact fun l x hx ↦ strict l x (fun heq ↦ hx (by rw [heq]; simp [H]))
      · intro l m _ x y hxy hl hm'
        have ex : x = a := Classical.byContradiction fun h' ↦ (strict l x h').not_ge hl
        have ey : y = a := Classical.byContradiction fun h' ↦ (strict m y h').not_ge hm'
        exact False.elim (hxy (ex.trans ey.symm))
    · apply rich hn hm hu o hz
      · rw [zi]; exact hi
      · exact fun x ↦ (bj x).trans_lt better
      · rw [zk]; exact fun x ↦ (bk x).trans_lt h


/-- Three agents and five goods admit a Pareto optimum with a single
deletion per bundle valid for all observers, even with tied singleton values. -/
theorem three_five (hn : Nat.card I = 3) (hm : Nat.card G = 5)
    (hu : ∀ l, StrictMono (u l)) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF 1 u X := by
  change Solved u
  have topAway (i : I) (a : G) : ∃ b, b ≠ a ∧ ∀ x, x ≠ a → u i {x} ≤ u i {b} := by
    have h : ({a}ᶜ : Set G).Nonempty := (ncard_pos (by toFinite_tac)).mp
      (by rw [ncard_compl,ncard_singleton,hm]; omega)
    simpa using favorite u i _ h
  by_cases unique : ∃ i a, ∀ x, x ≠ a → u i {x} < u i {a}
  · obtain ⟨i,a,ha⟩ := unique
    obtain ⟨j,k,o⟩ := others hn i
    obtain ⟨b,hb,hj⟩ := topAway j a
    apply plan hn hm hu o hb.symm _ hj _ (Or.inl (ha b hb))
    · intro x
      by_cases h : x = a
      · rw [h]
      · exact (ha x h).le
    · exact fun x hx ↦ ha x (fun h ↦ hx (by simp [h]))
  have away (i : I) (a : G) : ∃ b, b ≠ a ∧ Best u i b := by
    obtain ⟨b,hb,h⟩ := topAway i a
    have ha : u i {a} ≤ u i {b} := le_of_not_gt fun e ↦
      unique ⟨i,a,fun x hx ↦ (h x hx).trans_lt e⟩
    refine ⟨b,hb,fun x ↦ ?_⟩
    by_cases hx : x = a
    · rwa [hx]
    · exact h x hx
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  obtain ⟨j,k,o⟩ := others hn i
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card G)).1
  obtain ⟨a,_,hi⟩ := away i w
  obtain ⟨b,hba,hj⟩ := away j a
  by_contra bad
  have forceK (x) (hx : x ≠ a) (h : Best u k x) : x = b :=
    Classical.byContradiction fun h' ↦ bad (triple hn hm hu o hi hj h hba.symm hx.symm (Ne.symm h'))
  obtain ⟨c,hc,hk⟩ := away k a
  have kb : Best u k b := forceK c hc hk ▸ hk
  obtain ⟨d,hd,hd'⟩ := away k b
  have ka : Best u k a := by
    have he : d = a := Classical.byContradiction fun h ↦ hd (forceK d h hd')
    exact he ▸ hd'
  have hs (x) (hx : x ∉ ({a,b} : Set G)) : u i {x} < u i {a} := by
    apply lt_of_not_ge
    intro he
    have h : Best u i x := fun y ↦ (hi y).trans he
    exact bad (triple hn hm hu o h hj ka (by grind) (by grind) hba)
  exact bad (plan hn hm hu o hba.symm hi (fun x _ ↦ hj x) hs (.inr ⟨hj,kb⟩))

theorem three_at_most_five (hn : Nat.card I = 3) (hm : Nat.card G ≤ 5)
    (hu : ∀ l, StrictMono (u l)) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF 1 u X := by
  have := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  rcases hm.eq_or_lt with h | h
  · exact three_five hn h hu
  · exact few_goods hu (by omega) (by omega)

end FairMany
