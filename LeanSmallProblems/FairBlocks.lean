module

public import LeanSmallProblems.FairTwoExtra

/-! Reallocation of indivisible blocks, with an arbitrary number of gaps. -/

@[expose] public section

namespace FairMany
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I]
  {u : I → Set G → R} {Z Y : I → Set G} {D S : Set I} {q : I}

/-- Pareto optimality under permutations of the initial bundles only. -/
def BlockOptimal (u : I → Set G → R) (Z : I → Set G) : Prop :=
  ∀ f : I → I, Injective f → (∀ i, u i (Z i) ≤ u i (Z (f i))) →
    ∀ i, u i (Z (f i)) ≤ u i (Z i)

/-- A partial assignment of the objects indexed by D to recipients S. -/
private def Matching (u : I → Set G → R) (Z : I → Set G) (D : Set I) (q : I)
    (S : Set I) (f : I → I) : Prop :=
  InjOn f S ∧ f '' S = D ∧ ∀ i ∈ S, u i (Z i) ≤ u i (Z (f i)) ∧
    (i = q → u i (Z i) < u i (Z (f i)))

/-- The omitted objects may have arbitrary sizes. No cardinal relation
between the number of gaps and the size of a block is assumed. -/
theorem no_multi_gap (opt : BlockOptimal u Z)
    (want : ∀ j ∉ D, u q (Z q) < u q (Z j))
    {f : I → I} (hin : InjOn f S) (he : f '' S = D)
    (hw : ∀ i ∈ S, u i (Z i) ≤ u i (Z (f i)))
    (strict : q ∈ S → u q (Z q) < u q (Z (f q))) : False := by
  classical
  let agree := fun t : Set I × (I → I) ↦ {i | i ∈ t.1 ∧ t.2 i = i}
  have hm : Matching u Z D q S f :=
    ⟨hin,he,fun i hi ↦ ⟨hw i hi,fun e ↦ by subst i; exact strict hi⟩⟩
  obtain ⟨⟨T,g⟩,h,hmax⟩ := Set.Finite.exists_maximalFor agree
    {t | Matching u Z D q t.1 t.2} (by toFinite_tac) ⟨(S,f),hm⟩
  change Matching u Z D q T g at h
  obtain ⟨hg,eq,hv⟩ := h
  have mem (i) (hi : i ∈ T) : g i ∈ D := eq ▸ mem_image_of_mem g hi
  have fill (j) (hj : j ∉ T) (hne : j ≠ q) : j ∉ D := by
    intro hd
    obtain ⟨l,hl,hlj⟩ : j ∈ g '' T := eq.symm ▸ hd
    let T' := insert j (T \ {l})
    let g' := update g j j
    have hlj' : l ≠ j := by rintro rfl; contradiction
    have other (i) (hi : i ∈ T \ {l}) : g i ≠ j := fun e ↦ hi.2 (hg hi.1 hl (e.trans hlj.symm))
    have new : Matching u Z D q T' g' := by
      refine ⟨?_,?_,?_⟩
      · intro i hi k hk e
        have hx : ∀ a ∈ T \ {l}, a ≠ j := fun a ha h' ↦ hj (h' ▸ ha.1)
        have hy : ∀ a ∈ T \ {l}, g' a = g a := fun a ha ↦ by simp [g',hx a ha]
        have hz : g' j = j := by simp [g']
        rcases hi with rfl | hi <;> rcases hk with rfl | hk
        · rfl
        · exact False.elim (other k hk (by grind))
        · exact False.elim (other i hi (by grind))
        · exact hg hi.1 hk.1 (by rw [← hy i hi,← hy k hk]; exact e)
      · apply Subset.antisymm
        · rintro _ ⟨i,hi,rfl⟩
          by_cases e : i = j
          · simpa [g',e]
          · simpa [g',e] using mem i ((mem_insert_iff.mp hi).resolve_left e).1
        · intro x hx
          obtain ⟨i,hi,rfl⟩ : x ∈ g '' T := eq.symm ▸ hx
          by_cases e : i = l
          · exact ⟨j,mem_insert _ _,by simp [g',e,hlj]⟩
          have h : i ≠ j := fun e ↦ hj (e ▸ hi)
          exact ⟨i,Or.inr ⟨hi,e⟩,by simp [g',h]⟩
      · intro i hi
        by_cases e : i = j
        · subst i; simp [g',hne]
        · simpa [g',e] using hv i ((mem_insert_iff.mp hi).resolve_left e).1
    have sub : agree (T,g) ⊆ agree (T',g') := by
      rintro i ⟨hi,ei⟩
      change i ∈ T at hi
      change g i = i at ei
      have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
      have hil : i ≠ l := by rintro rfl; exact hij (ei.symm.trans hlj)
      exact ⟨Or.inr ⟨hi,hil⟩,by simp [g',hij,ei]⟩
    have rev : agree (T',g') ⊆ agree (T,g) := hmax (j := (T',g')) new sub
    exact hj (rev (show j ∈ agree (T',g') from ⟨mem_insert _ _,by simp [g']⟩)).1
  have pick : ∃ b, q ∉ T → b ∈ T ∧ b ∉ D := by
    by_cases hq : q ∈ T
    · exact ⟨q,by simp [hq]⟩
    have hn : ¬ T ⊆ D := by
      intro htd
      have hle : D.ncard ≤ T.ncard := by rw [← eq]; exact ncard_image_le
      have e := eq_of_subset_of_ncard_le htd hle
      exact (want q (by rwa [← e])).false
    exact (Set.not_subset.mp hn).imp fun _ h' _ ↦ h'
  obtain ⟨b,hb⟩ := pick
  let p := fun i ↦ if i ∈ T then g i else if i = q then b else i
  have outside (i) (hi : i ∉ T) : p i ∉ D := by
    by_cases e : i = q
    · subst i; simpa [p,hi] using (hb hi).2
    · simpa [p,hi,e] using fill i hi e
  have inj : Injective p := by
    intro i j e
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · exact hg hi hj (by simpa [p,hi,hj] using e)
      · exact False.elim (outside j hj (by rw [← e]; simpa [p,hi] using mem i hi))
    · by_cases hj : j ∈ T
      · exact False.elim (outside i hi (by rw [e]; simpa [p,hj] using mem j hj))
      · simp only [p,hi,hj,↓reduceIte] at e
        split_ifs at e <;> grind
  have better : u q (Z q) < u q (Z (p q)) := by
    by_cases hq : q ∈ T
    · simpa [p,hq] using (hv q hq).2 rfl
    · simpa [p,hq] using want b (hb hq).2
  apply better.not_ge
  apply opt p inj
  intro i
  by_cases hi : i ∈ T
  · simpa [p,hi] using (hv i hi).1
  by_cases e : i = q
  · subst i; exact better.le
  · simp [p,hi,e]


variable [Finite G]

/-- If s agents hold singletons, the others need at least two goods each. -/
private lemma count_bundle (hy : Feasible Y) (r : I → G) (hr : ∀ i, r i ∈ Y i)
    (j : I) :
    (Y j).ncard + 2 * Nat.card I ≤ Nat.card G + {i | Y i = {r i}}.ncard + 2 := by
  let B := {i | Y i ≠ {r i}}
  have hi : Injective r := fun i l e ↦ hy (hr i) (e.symm ▸ hr l)
  let L := B \ {j}
  have pick (i : L) : ∃ x ∈ Y i.val, x ≠ r i.val := by
    by_contra! h
    exact i.property.1 (Subset.antisymm (fun x he ↦ h x he)
      (singleton_subset_iff.mpr (hr i)))
  choose s hs hn using pick
  have hin : Injective s := fun i l e ↦ Subtype.ext (hy (hs i) (e.symm ▸ hs l))
  have hd : Disjoint (Y j) (r '' {j}ᶜ) := by
    rw [disjoint_left]
    rintro _ h ⟨i,hi',rfl⟩
    exact hi' (hy (hr i) h)
  have hd' : Disjoint (Y j ∪ r '' {j}ᶜ) (range s) := by
    rw [disjoint_left]
    rintro _ h ⟨i,rfl⟩
    rcases h with h | ⟨l,_,he⟩
    · exact i.property.2 (hy (hs i) h)
    · have hl : l = i.val := hy (he ▸ hr l) (hs i)
      exact hn i (he.symm.trans (congrArg r hl))
  have count := ncard_le_ncard (subset_univ ((Y j ∪ r '' {j}ᶜ) ∪ range s))
  rw [ncard_union_eq hd',ncard_union_eq hd,ncard_image_of_injective _ hi,
    ncard_range_of_injective hin,Nat.card_coe_set_eq,ncard_univ,ncard_compl,
    ncard_singleton] at count
  have hl : B.ncard ≤ L.ncard + 1 := by simpa [L] using ncard_le_ncard_sdiff_add_ncard B {j}
  have hc := ncard_add_ncard_compl {i | Y i = {r i}}
  change _ + B.ncard = _ at hc
  omega

/-- D indexes the designated objects and its complement indexes h other blocks. If q prefers every
block to its initial bundle, boosting q forces strictly fewer than d
singletons in every dominating allocation. -/
theorem block_bound {H : Set G} {k : ℕ} (hk : 0 < k)
    (hu : ∀ i, StrictMono (u i)) (hz : Feasible Z) (opt : BlockOptimal u Z)
    (cover : ∀ x, x ∈ H ↔ ∃ i ∈ D, Z i = {x})
    (cheap : ∀ x ∉ H, ∀ i, u i {x} < u i (Z i))
    (want : ∀ j ∉ D, u q (Z q) < u q (Z j))
    (spare : ∃ e, ∀ i, e ∉ Z i)
    (hm : Nat.card G ≤ Nat.card I + k + Dᶜ.ncard) :
    ∃ Y, Feasible Y ∧ (∀ x, ∃ i, x ∈ Y i) ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  have : Nonempty I := ⟨q⟩
  obtain ⟨e,he⟩ := spare
  let W := update Z q (insert e (Z q))
  have hw : Feasible W := by
    intro i j x hi hj
    simp only [W, update_apply] at hi hj
    split_ifs at hi hj <;> grind [Feasible]
  obtain ⟨Y,hy,ha,hp,hv⟩ := extend hu hw
  have gain : u q (Z q) < u q (Y q) :=
    lt_of_lt_of_le (hu q (ssubset_insert (he q))) (by simpa [W] using hv q)
  have base (i) : u i (Z i) ≤ u i (Y i) := by
    by_cases h : i = q
    · subst i; exact gain.le
    · simpa [W,h] using hv i
  have ne (i) : (Y i).Nonempty := by
    have out : e ∉ H := by
      intro h
      obtain ⟨l,_,hl⟩ := (cover e).mp h
      exact he l (by simp [hl])
    have hb := (cheap e out i).trans_le (base i)
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem] at hb
    exact hb.not_ge ((hu i).monotone (empty_subset _))
  choose r hr using ne
  let S := {i | Y i = {r i}}
  have hi : Injective r := fun i l h ↦ hy (hr i) (h.symm ▸ hr l)
  have pick (i : I) : ∃ l, i ∈ S → l ∈ D ∧ Z l = {r i} := by
    by_cases h : i ∈ S
    · have hri : r i ∈ H := by
        by_contra hn
        have ht := (cheap _ hn i).trans_le (base i)
        rw [show Y i = {r i} from h] at ht
        exact lt_irrefl _ ht
      obtain ⟨l,hl⟩ := (cover _).mp hri
      exact ⟨l,fun _ ↦ hl⟩
    · exact ⟨i,fun he' ↦ False.elim (h he')⟩
  choose f hf using pick
  have finj : InjOn f S := by
    intro i h l h' eq
    apply hi
    simpa using ((hf i h).2.symm.trans ((congrArg Z eq).trans (hf l h').2))
  have sub : f '' S ⊆ D := by
    rintro _ ⟨i,h,rfl⟩
    exact (hf i h).1
  have lt : S.ncard < D.ncard := by
    by_contra! h
    have eq := eq_of_subset_of_ncard_le sub
      (h.trans (ncard_le_ncard_of_injOn f (fun _ hi' ↦ mem_image_of_mem _ hi') finj))
    refine no_multi_gap opt want finj eq ?_ ?_
    · intro i hi'
      rw [(hf i hi').2,← show Y i = {r i} from hi']
      exact base i
    · intro hq
      rw [(hf q hq).2,← show Y q = {r q} from hq]
      exact gain
  refine ⟨Y,hy,ha,hp,fun j ↦ ?_⟩
  by_cases small : (Y j).ncard ≤ k
  · refine ⟨Y j,Subset.rfl,small,fun i ↦ ?_⟩
    rw [sdiff_self]
    exact (hu i).monotone (empty_subset _)
  have bound := count_bundle hy r hr j
  change _ ≤ Nat.card G + S.ncard + 2 at bound
  have := ncard_add_ncard_compl D
  have hj : j ∉ S := by
    intro h
    rw [show Y j = {r j} from h,ncard_singleton] at small
    omega
  have outside : ¬ Y j ⊆ H := by
    intro h
    have hab : Y j ∪ r '' S ⊆ H := by
      rintro x (hx | ⟨i,hi',rfl⟩)
      · exact h hx
      · exact (cover _).mpr ⟨f i,hf i hi'⟩
    have hd : Disjoint (Y j) (r '' S) := by
      rw [disjoint_left]
      rintro _ hx ⟨i,hi',rfl⟩
      exact hj (hy (hr i) hx ▸ hi')
    have hcard := ncard_le_ncard hab
    rw [ncard_union_eq hd,ncard_image_of_injective _ hi] at hcard
    have le : H.ncard ≤ D.ncard := by
      have hh (x : H) := (cover _).mp x.property
      choose l hl heq using hh
      have hi' : Injective l := by
        intro a b e'
        apply Subtype.ext
        simpa using ((heq a).symm.trans ((congrArg Z e').trans (heq b)))
      have sub' : range l ⊆ D := range_subset_iff.mpr hl
      simpa [ncard_range_of_injective hi',Nat.card_coe_set_eq] using ncard_le_ncard sub'
    omega
  obtain ⟨x,hx,hout⟩ := Set.not_subset.mp outside
  refine ⟨Y j \ {x},sdiff_subset,?_,fun i ↦ ?_⟩
  · rw [ncard_sdiff_singleton_of_mem hx]; omega
  · exact ((hu i).monotone (show Y j \ (Y j \ {x}) ⊆ {x} by grind)).trans
      ((cheap x hout i).le.trans (base i))


/-- A second certificate with no restrictions on singleton rankings outside S.
Each member of S starts above all singleton values, so no such agent can
receive a singleton in a weak Pareto improvement. -/
theorem count_bound [Nonempty I] {k : ℕ} (hu : ∀ i, StrictMono (u i))
    (hz : Feasible Z) (hne : ∀ i, (Z i).Nonempty)
    (strong : ∀ i ∈ S, ∀ x, u i {x} < u i (Z i))
    (hm : Nat.card G + 2 ≤ Nat.card I + k + S.ncard) :
    ∃ Y, Feasible Y ∧ (∀ x, ∃ i, x ∈ Y i) ∧ Efficient u Y ∧
      (∀ j, (Y j).ncard ≤ k) ∧ UniformEF k u Y := by
  obtain ⟨Y,hy,ha,hp,hv⟩ := extend hu hz
  have ne (i) : (Y i).Nonempty := by
    by_contra he
    have h := hv i
    rw [not_nonempty_iff_eq_empty.mp he] at h
    exact (hu i ((hne i).empty_ssubset)).not_ge h
  choose r hr using ne
  have sub : {i | Y i = {r i}} ⊆ Sᶜ := by
    intro i hi hs
    have hlt := (strong i hs (r i)).trans_le (hv i)
    rw [show Y i = {r i} from hi] at hlt
    exact lt_irrefl _ hlt
  have bound (j) : (Y j).ncard ≤ k := by
    have := count_bundle hy r hr j
    have := ncard_le_ncard sub
    have := ncard_add_ncard_compl S
    omega
  refine ⟨Y,hy,ha,hp,bound,fun j ↦ ⟨Y j,Subset.rfl,bound j,?_⟩⟩
  intro i
  rw [sdiff_self]
  exact (hu i).monotone (empty_subset _)

/-- In the n+2k regime, k+2 disjoint pairs beating the respective
recipients' best singletons suffice. The remaining agents are unrestricted. -/
theorem disjoint_pairs [Nonempty I] {k : ℕ}
    (hm : Nat.card G = Nat.card I + 2 * k) (hk : 2 ≤ k)
    (hu : ∀ i, StrictMono (u i)) (hc : S.ncard = k + 2)
    (a b : S → G) (ha : Injective a) (hb : Injective b)
    (hd : Disjoint (range a) (range b))
    (strong : ∀ i : S, ∀ x, u i.val {x} < u i.val {a i,b i}) :
    ∃ Y, Feasible Y ∧ (∀ x, ∃ i, x ∈ Y i) ∧ Efficient u Y ∧
      (∀ j, (Y j).ncard ≤ k) ∧ UniformEF k u Y := by
  classical
  let L := (range a ∪ range b)ᶜ
  have enough : Nat.card (↥Sᶜ) ≤ Nat.card (↥L) := by
    unfold L
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,ncard_compl,ncard_compl,
      ncard_union_eq hd,ncard_range_of_injective ha,ncard_range_of_injective hb,
      Nat.card_coe_set_eq]
    have := ncard_le_card S
    omega
  let := Fintype.ofFinite (↥Sᶜ)
  let := Fintype.ofFinite (↥L)
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le
    (by simpa only [Nat.card_eq_fintype_card] using enough :
      Fintype.card (↥Sᶜ) ≤ Fintype.card (↥L))
  let Z := fun i ↦ if h : i ∈ S then ({a ⟨i,h⟩,b ⟨i,h⟩} : Set G) else {(f ⟨i,h⟩).val}
  have ab (i j : S) : a i ≠ b j := by
    intro e
    exact disjoint_left.mp hd (mem_range_self i) ⟨j,e.symm⟩
  have af (i : S) (j : ↥Sᶜ) : a i ≠ (f j).val := fun e ↦ (f j).property (.inl ⟨i,e⟩)
  have bf (i : S) (j : ↥Sᶜ) : b i ≠ (f j).val := fun e ↦ (f j).property (.inr ⟨i,e⟩)
  have hz : Feasible Z := by
    intro i j x hi hj
    unfold Z at hi hj
    split at hi <;> split at hj
    · simp only [mem_insert_iff,mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with e | e
      · exact congrArg Subtype.val (ha e)
      · exact False.elim (ab _ _ e)
      · exact False.elim (ab _ _ e.symm)
      · exact congrArg Subtype.val (hb e)
    · simp only [mem_insert_iff,mem_singleton_iff] at hi hj
      exact hi.elim (fun e ↦ False.elim (af _ _ (e.symm.trans hj)))
        (fun e ↦ False.elim (bf _ _ (e.symm.trans hj)))
    · simp only [mem_insert_iff,mem_singleton_iff] at hi hj
      exact hj.elim (fun e ↦ False.elim (af _ _ (e.symm.trans hi)))
        (fun e ↦ False.elim (bf _ _ (e.symm.trans hi)))
    · simp only [mem_singleton_iff] at hi hj
      exact congrArg Subtype.val (f.injective (Subtype.ext (hi.symm.trans hj)))
  refine count_bound (S := S) hu hz ?_ ?_ (by omega)
  · intro i; unfold Z; split <;> simp
  · intro i hi x; simpa [Z,hi] using strong ⟨i,hi⟩ x

end FairMany
