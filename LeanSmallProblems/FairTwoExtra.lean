module

public import LeanSmallProblems.FairMany

/-! Uniform EFk and Pareto optimality with at most k + 1 extra goods. -/

@[expose] public section

namespace FairMany
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {P Q : Set G} {X Z : I → Set G}

private def Outcome (k : ℕ) (u : I → Set G → R) : Prop :=
  ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X

-- Use k = t + 1 so positivity holds by construction.
variable {t : ℕ}

omit [Finite I] in
/-- Each agent receiving a second good uses at least one extra item. -/
private lemma second (hm : Nat.card G = Nat.card I + (t + 2))
    (hx : Feasible X)
    (r : I → G) (hr : ∀ i, r i ∈ X i) :
    {i | X i ≠ {r i}}.ncard ≤ t + 2 := by
  let B := {i | X i ≠ {r i}}
  have hi : Injective r := fun i j h ↦ hx (hr i) (h.symm ▸ hr j)
  have h (i : B) : ∃ x ∈ X i, x ≠ r i := by
    by_contra! he
    exact i.property (Subset.antisymm (fun x h' ↦ he x h') (singleton_subset_iff.mpr (hr i)))
  choose s hs ht using h
  have hin : Injective s := fun i j he ↦ Subtype.ext (hx (hs i) (he.symm ▸ hs j))
  have sub : range s ⊆ (range r)ᶜ := by
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    have eq : j = i.val := hx (hj ▸ hr j) (hs i)
    exact ht i (hj.symm.trans (congrArg r eq))
  have hc := ncard_le_ncard sub
  rw [ncard_range_of_injective hin, Nat.card_coe_set_eq, ncard_compl,
    ncard_range_of_injective hi, hm] at hc
  simpa using hc

/-- A bundle of size k+1 must contain a pool item if more agents than outside
goods require an outside good whenever they receive a singleton. -/
private lemma middle_pool (hm : Nat.card G = Nat.card I + (t + 2))
    (hx : Feasible X) (hn : ∀ i, (X i).Nonempty) {D : Set I}
    (hd : Pᶜ.ncard < D.ncard)
    (hs : ∀ i ∈ D, ∀ x, X i = {x} → x ∉ P)
    {j : I} (hj : (X j).ncard = t + 2) : (X j ∩ P).Nonempty := by
  choose r hr using hn
  have hi : Injective r := fun i l h ↦ hx (hr i) (h.symm ▸ hr l)
  let B := {i | X i ≠ {r i}}
  have hb : B.ncard ≤ t + 2 := second hm hx r hr
  have hsing (i) (h : i ∈ D \ B) : X i = {r i} := not_not.mp h.2
  by_contra he
  have sub : X j ∪ r '' (D \ B) ⊆ Pᶜ := by
    rintro x (h | ⟨i,h,rfl⟩)
    · exact fun ht ↦ he ⟨x,h,ht⟩
    · exact hs i h.1 _ (hsing i h)
  have dis : Disjoint (X j) (r '' (D \ B)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨i,hi',rfl⟩
    have e := hx h (hr i)
    subst j
    rw [hsing i hi', ncard_singleton] at hj
    omega
  have := ncard_le_ncard sub
  rw [ncard_union_eq dis, ncard_image_of_injective _ hi] at this
  have := ncard_le_ncard_sdiff_add_ncard D B
  omega

private lemma finish_extra [Nonempty I] (hm : Nat.card G = Nat.card I + (t + 2))
    (hu : ∀ i, StrictMono (u i)) (hz : Feasible Z) (hp : P.Nonempty)
    (hw : ∀ x ∈ P, ∀ i, u i {x} ≤ u i (Z i))
    {D : Set I} (hd : Pᶜ.ncard < D.ncard)
    (hs : ∀ x ∈ P, ∀ i ∈ D, u i {x} < u i (Z i))
    (big : ∀ Y, Feasible Y → (∀ i, u i (Z i) ≤ u i (Y i)) →
      ∀ j, (Y j).ncard = t + 3 → ∀ r : I → G, Injective r →
        (∀ i, i ≠ j → Y i = {r i}) →
        ∃ A ⊆ Y j, A.ncard ≤ t + 1 ∧ ∀ i, u i (Y j \ A) ≤ u i (Y i)) : Outcome (t + 1) u := by
  obtain ⟨X,hx,ha,he,hv⟩ := extend hu hz
  have hn (i) : (X i).Nonempty := by
    obtain ⟨x,h⟩ := hp
    by_contra e
    have ht := (hw x h i).trans (hv i)
    rw [not_nonempty_iff_eq_empty.mp e] at ht
    exact (hu i empty_ssubset_singleton).not_ge ht
  refine ⟨X,hx,ha,he,fun j ↦ ?_⟩
  by_cases h : t + 2 < (X j).ncard
  · obtain ⟨hc,r,hi,hr⟩ := large hx hn hm.le h
    exact big X hx hv j hc r hi hr
  by_cases h' : (X j).ncard ≤ t + 1
  · refine ⟨X j,Subset.rfl,h',fun i ↦ ?_⟩
    rw [sdiff_self]
    exact (hu i).monotone (empty_subset _)
  have single (i) (hi : i ∈ D) (x) (e : X i = {x}) (ht : x ∈ P) : False := by
    have := (hs x ht i hi).trans_le (hv i)
    rw [e] at this
    exact lt_irrefl _ this
  obtain ⟨x,hx',ht⟩ := middle_pool hm hx hn hd single (show (X j).ncard = t + 2 by omega)
  refine ⟨X j \ {x},sdiff_subset,?_,fun i ↦ ?_⟩
  · rw [ncard_sdiff_singleton_of_mem hx']; omega
  · exact ((hu i).monotone (show X j \ (X j \ {x}) ⊆ {x} by grind)).trans
      ((hw x ht i).trans (hv i))


/-- A token allocation uses one two-good token Q and singletons outside P. -/
private def Tokens (P Q : Set G) (Z : I → Set G) : Prop :=
  Feasible Z ∧ ∀ i, Z i = Q ∨ ∃ x ∉ P, Z i = {x}

private def Gap (u : I → Set G → R) (P : Set G) (Z : I → Set G) (q : I)
    (f : I → G) (r : I) : Prop :=
  InjOn f {r}ᶜ ∧ f '' {r}ᶜ = Pᶜ ∧
    ∀ i, i ≠ r → u i (Z i) ≤ u i {f i} ∧ (i = q → u i (Z i) < u i {f i})

/-- A partial singleton assignment cannot strictly improve q while leaving
only one gap. Move the gap to increase agreement with the token optimum. -/
private lemma no_gap (hz : Tokens P Q Z) (hq : Q ⊆ P)
    (opt : ∀ W, Tokens P Q W → (∀ i, u i (Z i) ≤ u i (W i)) → ∀ i, u i (W i) ≤ u i (Z i))
    {q : I} (bad : u q (Z q) < u q Q)
    {f : I → G} {r : I} (gap : Gap u P Z q f r) : False := by
  classical
  let agree := fun t : (I → G) × I ↦ {i | i ≠ t.2 ∧ Z i = {t.1 i}}
  obtain ⟨⟨g,j⟩,h,hmax⟩ := Set.Finite.exists_maximalFor agree
    {t | Gap u P Z q t.1 t.2} (by toFinite_tac) ⟨(f,r),gap⟩
  change Gap u P Z q g j at h
  obtain ⟨hin,he,hw⟩ := h
  have out (i) (hi : i ≠ j) : g i ∉ P := by
    change g i ∈ Pᶜ
    rw [← he]
    exact ⟨i,hi,rfl⟩
  by_cases b : j = q ∨ Z j = Q
  · let W := fun i ↦ if i = j then Q else ({g i} : Set G)
    have ht : Tokens P Q W := by
      constructor
      · intro i l x hi hl
        unfold W at hi hl
        split_ifs at hi hl with h₁ h₂ h₃
        · exact h₁.trans h₂.symm
        · exact False.elim (out l h₂ ((show x = g l from hl) ▸ hq hi))
        · exact False.elim (out i h₁ ((show x = g i from hi) ▸ hq hl))
        · exact hin h₁ h₃ ((show x = g i from hi).symm.trans hl)
      · intro i
        unfold W
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨_,out i (by assumption),rfl⟩
    have hle (i) : u i (Z i) ≤ u i (W i) := by
      unfold W
      split
      · subst i
        rcases b with rfl | e
        · exact bad.le
        · rw [e]
      · exact (hw i (by assumption)).1
    have hn := opt W ht hle q
    by_cases e : q = j
    · exact bad.not_ge (by simpa [W,e] using hn)
    · exact (hw q e).2 rfl |>.not_ge (by simpa [W,e] using hn)
  have hj : j ≠ q := fun e ↦ b (.inl e)
  obtain ⟨x,hx,hzj⟩ := (hz.2 j).resolve_left (fun e ↦ b (.inr e))
  obtain ⟨l,hl,hlx⟩ : x ∈ g '' {j}ᶜ := he.symm ▸ (show x ∈ Pᶜ from hx)
  change l ≠ j at hl
  let g' := fun i ↦ if i = j then x else g i
  have new : Gap u P Z q g' l := by
    refine ⟨?_,?_,?_⟩
    · intro i hi k hk e
      change i ≠ l at hi
      change k ≠ l at hk
      have hh : ∀ p, p ≠ j → g p = x → p = l := fun p hp ep ↦ hin hp hl (ep.trans hlx.symm)
      unfold g' at e
      split_ifs at e <;> first | exact hin (by assumption) (by assumption) e | grind
    · rw [← he]
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, g']
      constructor
      · rintro ⟨i,hi,rfl⟩
        split
        · exact ⟨l,hl,hlx⟩
        · exact ⟨i,by assumption,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        by_cases h : i = l
        · exact ⟨j,hl.symm,by simp [h,hlx]⟩
        · exact ⟨i,h,by simp [hi]⟩
    · intro i _
      by_cases h : i = j
      · subst i; simp [g',hzj,hj]
      · simpa [g',h] using hw i h
  have sub : agree (g,j) ⊆ agree (g',l) := by
    rintro i ⟨hi,ei⟩
    change i ≠ j at hi
    change Z i = {g i} at ei
    refine ⟨?_,by simpa [g',hi]⟩
    change i ≠ l
    rintro rfl
    exact hl (hz.1 (show x ∈ Z i by rw [ei,hlx]; simp) (by rw [hzj]; simp))
  have rev : agree (g',l) ⊆ agree (g,j) := hmax (j := (g',l)) new sub
  exact (rev (show j ∈ agree (g',l) from ⟨hl.symm,by simp [g',hzj]⟩)).1 rfl


omit [Finite I] [Finite G] in
private lemma boost (hu : ∀ i, StrictMono (u i)) (hz : Feasible Z)
    {e : G} (he : ∀ i, e ∉ Z i) (q : I) :
    ∃ W, Feasible W ∧ (∀ i, u i (Z i) ≤ u i (W i)) ∧ u q (Z q) < u q (W q) := by
  classical
  let W := update Z q (insert e (Z q))
  have ht := hu q (ssubset_insert (he q))
  refine ⟨W, ?_, ?_, by simpa [W] using ht⟩
  · intro i j x hi hj
    simp only [W, update_apply] at hi hj
    split_ifs at hi hj <;> grind [Feasible]
  · intro i
    by_cases h : i = q
    · subst i; simpa [W] using ht.le
    · simp [W,h]

/-- With exactly k+2 pool goods, first optimize over token assignments.
If q still wants Q, an unused pool item forces a strict improvement for q. -/
private lemma tight [Nonempty I] (hm : Nat.card G = Nat.card I + (t + 2))
    (hu : ∀ i, StrictMono (u i)) (hp : P.ncard = t + 3)
    {e : G} (he : e ∈ P) (hfree : e ∉ Q) (hQ : Q ⊆ P) (hc : Q.ncard = 2)
    (hz : Tokens P Q Z)
    (hs : ∀ x ∈ P, ∀ i, u i {x} < u i (Z i)) : Outcome (t + 1) u := by
  classical
  let C := Q
  let V := fun Y : I → Set G ↦ fun i ↦ u i (Y i)
  obtain ⟨W,⟨hw,hwz⟩,hmx⟩ := Set.Finite.exists_maximalFor V
    {Y | Tokens P C Y ∧ V Z ≤ V Y} (by toFinite_tac) ⟨Z,hz,le_rfl⟩
  have opt (Y) (hy : Tokens P C Y) (hl : ∀ i, u i (W i) ≤ u i (Y i)) :
      ∀ i, u i (Y i) ≤ u i (W i) := hmx (j := Y) ⟨hy,le_trans hwz hl⟩ hl
  have aux : ∃ A, Feasible A ∧ V W ≤ V A ∧
      ((∀ i, u i C ≤ u i (W i)) ∨ ∃ q, u q (W q) < u q C ∧ u q (W q) < u q (A q)) := by
    by_cases h : ∀ i, u i C ≤ u i (W i)
    · exact ⟨W,hw.1,le_rfl,.inl h⟩
    push Not at h
    obtain ⟨q,hq⟩ := h
    have free (i) : e ∉ W i := by
      rcases hw.2 i with hi | ⟨x,hx,hi⟩
      · simpa [hi,C]
      · rw [hi]; exact fun h' ↦ hx ((show e = x from h') ▸ he)
    obtain ⟨A,ha,hv,hq'⟩ := boost hu hw.1 free q
    exact ⟨A,ha,hv,.inr ⟨q,hq,hq'⟩⟩
  obtain ⟨A,ha,hv,hcase⟩ := aux
  have hd : Pᶜ.ncard < (univ : Set I).ncard := by
    rw [ncard_univ,ncard_compl,hp]; have := Nat.card_pos (α := I); omega
  have cheap (x) (hx : x ∈ P) (i) := ((hs x hx i).trans_le (hwz i)).trans_le (hv i)
  refine finish_extra hm hu ha ⟨e,he⟩ (fun x h i ↦ (cheap x h i).le) hd
    (fun x h i _ ↦ cheap x h i) ?_
  intro Y hy hval j hsize r hr hsing
  have safe (i) (hi : i ≠ j) : r i ∉ P := by
    intro h
    have hlt := (cheap _ h i).trans_le (hval i)
    rw [hsing i hi] at hlt
    exact lt_irrefl _ hlt
  have eq : r '' {j}ᶜ = Pᶜ := by
    refine eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨i,hi,rfl⟩
      exact safe i hi
    · rw [ncard_image_of_injective _ hr,ncard_compl,ncard_compl,ncard_singleton,hp]; omega
  rcases hcase with hall | ⟨q,hq,hi⟩
  · have sub : Y j ⊆ P := by
      intro x hx
      by_contra h
      obtain ⟨i,hij,rfl⟩ : x ∈ r '' {j}ᶜ := eq.symm ▸ (show x ∈ Pᶜ from h)
      exact hij (hy (by rw [hsing i hij]; simp : r i ∈ Y i) hx)
    have eq' : Y j = P := eq_of_subset_of_ncard_le sub (by omega)
    refine ⟨Y j \ C,sdiff_subset,?_,?_⟩
    · rw [eq', ncard_sdiff hQ,hp,hc]; omega
    intro i
    have hsub : Y j \ (Y j \ C) ⊆ C := by grind
    exact ((hu i).monotone hsub).trans (((hall i).trans (hv i)).trans (hval i))
  · exfalso
    apply no_gap hw (show C ⊆ P from hQ) opt hq (f := r) (r := j)
    refine ⟨hr.injOn,eq,?_⟩
    intro i hij
    rw [← hsing i hij]
    exact ⟨(hv i).trans (hval i),fun h ↦ by subst i; exact hi.trans_le (hval q)⟩


/-- Reserve a favorite pool item for p, using equal-value exchanges if needed. -/
private lemma prepare (hm : Nat.card G = Nat.card I + (t + 2))
    (u : I → Set G → R) (p : I) :
    ∃ (f : I → G) (P : Set G), Injective f ∧ Pᶜ ⊆ range f ∧ f p ∈ P ∧
      (∀ x ∈ P, ∀ i, u i {x} ≤ u i {f i}) ∧
      ∀ x ∈ P, ∀ i, f i ∉ P → u i {x} < u i {f i} := by
  classical
  let J := ({p}ᶜ : Set I)
  have hj : Nat.card J = Nat.card I - 1 := by
    rw [Nat.card_coe_set_eq]; unfold J; rw [ncard_compl,ncard_singleton]
  let v := fun i : J ↦ u i.val
  obtain ⟨f,P,hf,hpool,hr,hw,hs⟩ := pool_exists v (by omega : Nat.card J ≤ Nat.card G)
  have hp : P.Nonempty := by
    have := ncard_le_ncard hr
    rw [ncard_range_of_injective hf] at this
    have := ncard_add_ncard_compl P
    apply (ncard_pos (s := P) (by toFinite_tac)).mp
    omega
  obtain ⟨c,hc,hmax⟩ := Set.Finite.exists_maximalFor
    (fun x ↦ u p {x}) P (by toFinite_tac) hp
  obtain ⟨g,hg,hfree,he,hfix⟩ := hpool c hc
  let F := fun i ↦ if h : i = p then c else g ⟨i,h⟩
  have fp : F p = c := by simp [F]
  have fg (i : J) : F i.val = g i := by
    have h : i.val ≠ p := i.property
    simp [F,h]
  have sub : Pᶜ ⊆ range F := by
    intro x hx
    obtain ⟨i,rfl⟩ := hr hx
    exact ⟨i, (fg i).trans (hfix i hx)⟩
  have hi : Injective F := by
    intro i j hij
    unfold F at hij
    split_ifs at hij with h h'
    · exact h.trans h'.symm
    · exact False.elim (hfree ⟨_,hij.symm⟩)
    · exact False.elim (hfree ⟨_,hij⟩)
    · exact congrArg Subtype.val (hg hij)
  refine ⟨F,P,hi,sub,fp.symm ▸ hc,?_,?_⟩
  · intro x hx i
    by_cases h : i = p
    · subst i
      rw [fp]
      exact le_of_not_gt fun ht ↦ ht.not_ge (hmax hx ht.le)
    let l : J := ⟨i,h⟩
    change v l {x} ≤ v l {F l.val}
    rw [fg,he]
    exact hw x hx l
  · intro x hx i hout
    have h : i ≠ p := by rintro rfl; exact hout (fp.symm ▸ hc)
    let l : J := ⟨i,h⟩
    obtain ⟨t,ht⟩ := hr hout
    have eq : t.val = i := hi ((fg t).trans ((hfix t (ht.symm ▸ hout)).trans ht))
    have eql : t = l := Subtype.ext eq
    subst t
    change v l {x} < v l {F i}
    rw [← ht]
    exact hs x hx l (ht.symm ▸ hout)


/-- If there is a second flexible agent, two strict upgrades exclude bundles of size k+2. -/
private lemma slack [Nonempty I] (hm : Nat.card G = Nat.card I + (t + 2))
    (hu : ∀ i, StrictMono (u i)) (hz : Feasible Z) (hp : P.Nonempty)
    (hw : ∀ x ∈ P, ∀ i, u i {x} ≤ u i (Z i))
    {D : Set I} (hd : Pᶜ.ncard + 1 < D.ncard)
    (hs : ∀ x ∈ P, ∀ i ∈ D, u i {x} < u i (Z i)) : Outcome (t + 1) u := by
  apply finish_extra hm hu hz hp hw (show Pᶜ.ncard < D.ncard by omega) hs
  intro Y _ hv j _ r hr hsing
  have sub : r '' (D \ {j}) ⊆ Pᶜ := by
    rintro _ ⟨i,hi,rfl⟩ ht
    have h := (hs _ ht i hi.1).trans_le (hv i)
    rw [hsing i hi.2] at h
    exact lt_irrefl _ h
  have hle := ncard_le_ncard sub
  rw [ncard_image_of_injective _ hr] at hle
  have h := ncard_le_ncard_sdiff_add_ncard D {j}
  rw [ncard_singleton] at h
  omega

private lemma exact_extra [Nonempty I] (hm : Nat.card G = Nat.card I + (t + 2))
    (hu : ∀ i, StrictMono (u i)) : Outcome (t + 1) u := by
  classical
  obtain ⟨p⟩ := ‹Nonempty I›
  obtain ⟨f,P,hf,hr,hp,hw,hs⟩ := prepare hm u p
  have htwo : 1 < (range f)ᶜ.ncard := by
    rw [ncard_compl,ncard_range_of_injective hf,hm]; omega
  obtain ⟨b,e,hb,he,hbe⟩ := (one_lt_ncard_iff (by toFinite_tac)).mp htwo
  change b ∉ range f at hb
  change e ∉ range f at he
  have bp : b ∈ P := Classical.byContradiction fun h ↦ hb (hr h)
  have ep : e ∈ P := Classical.byContradiction fun h ↦ he (hr h)
  let Z := fun i ↦ insert (f i) (if i = p then {b} else (∅ : Set G))
  have zp : Z p = {f p,b} := by simp [Z]
  have zo (i) (h : i ≠ p) : Z i = {f i} := by simp [Z,h]
  have hz : Feasible Z := by
    intro i j x hi hj
    have hne (l) : f l ≠ b := fun h ↦ hb ⟨l,h⟩
    simp only [Z,mem_insert_iff] at hi hj
    split_ifs at hi hj <;> grind [Injective]
  have free (i) : e ∉ Z i := by
    have h : f i ≠ e := fun h ↦ he ⟨i,h⟩
    by_cases hi : i = p
    · subst i; simp [zp,h.symm,hbe.symm]
    · simp [zo i hi,h.symm]
  have le (i) : u i {f i} ≤ u i (Z i) :=
    (hu i).monotone (singleton_subset_iff.mpr (mem_insert _ _))
  let D := f ⁻¹' Pᶜ
  have hd : D.ncard = Pᶜ.ncard := ncard_preimage_of_injective_subset_range hf hr
  have hdp : p ∉ D := fun h ↦ h hp
  have hd' : (insert p D).ncard = Pᶜ.ncard + 1 := by
    rw [ncard_insert_of_notMem hdp,hd]
  have strong (x) (hx : x ∈ P) (i) (hi : i ∈ insert p D) : u i {x} < u i (Z i) := by
    rcases hi with rfl | h
    · apply (hw x hx i).trans_lt
      apply hu i
      rw [zp]
      have hne : f i ≠ b := fun h ↦ hb ⟨i,h⟩
      exact ⟨by simp, fun h ↦ hne.symm (h (by simp : b ∈ ({f i,b} : Set G)))⟩
    · exact (hs x hx i h).trans_le (le i)
  by_cases hall : ∀ i, i ∈ insert p D
  · have eq : insert p D = univ := eq_univ_of_forall hall
    rw [eq,ncard_univ] at hd'
    have hcard : P.ncard = t + 3 := by have := ncard_add_ncard_compl P; omega
    have hne : f p ≠ b := fun h ↦ hb ⟨p,h⟩
    have hQ : ({f p,b} : Set G) ⊆ P := insert_subset hp (singleton_subset_iff.mpr bp)
    refine tight hm hu hcard ep ?_ hQ (ncard_pair hne) ⟨hz,?_⟩
      (fun x hx i ↦ strong x hx i (hall i))
    · rw [← zp]; exact free p
    intro i
    rcases hall i with h | h
    · subst i; exact Or.inl zp
    · exact Or.inr ⟨f i,h,zo i (fun hi ↦ hdp (hi ▸ h))⟩
  · push Not at hall
    obtain ⟨q,hq⟩ := hall
    obtain ⟨W,ha,hv,huq⟩ := boost hu hz free q
    have count : Pᶜ.ncard + 1 < (insert q (insert p D)).ncard := by
      rw [ncard_insert_of_notMem hq,hd']; omega
    refine slack hm hu ha ⟨_,hp⟩
      (fun x hx i ↦ (hw x hx i).trans ((le i).trans (hv i))) count ?_
    rintro x hx i (rfl | hi)
    · exact ((hw x hx i).trans (le i)).trans_lt huq
    · exact (strong x hx i hi).trans_le (hv i)

/-- Uniform EFk and Pareto optimality for n agents and at most n+k+1 goods. -/
theorem extra_goods [Nonempty I] {k : ℕ} (hk : 0 < k)
    (hm : Nat.card G ≤ Nat.card I + k + 1) (hu : ∀ i, StrictMono (u i)) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  rcases hm.eq_or_lt with h | h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact exact_extra (t := t) (by omega) hu
  · exact few_goods hu hk (by omega)

/-- Any positive finite number of agents, at most two more goods than agents.
Only strict monotonicity under inclusion is assumed. -/
theorem two_extra [Nonempty I] (hm : Nat.card G ≤ Nat.card I + 2)
    (hu : ∀ i, StrictMono (u i)) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF 1 u X := by
  exact extra_goods (by omega) (by omega) hu

end FairMany
