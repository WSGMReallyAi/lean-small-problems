module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset

/-! Many agents, strict inclusion preferences, arbitrary ties between incomparable bundles. -/

@[expose] public section

namespace FairMany

open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}

/-- Partial allocation. Maximality will force all goods to be assigned. -/
def Feasible (X : I → Set G) : Prop :=
  ∀ ⦃i j x⦄, x ∈ X i → x ∈ X j → i = j

def Efficient (u : I → Set G → R) (X : I → Set G) : Prop :=
  ∀ Y, Feasible Y → (∀ i, u i (X i) ≤ u i (Y i)) → ∀ i, u i (Y i) ≤ u i (X i)

def EF (k : ℕ) (u : I → Set G → R) (X : I → Set G) : Prop :=
  ∀ i j, ∃ D ⊆ X j, D.ncard ≤ k ∧ u i (X j \ D) ≤ u i (X i)

/-- One deletion choice per bundle works for every observer. -/
def UniformEF (k : ℕ) (u : I → Set G → R) (X : I → Set G) : Prop :=
  ∀ j, ∃ D ⊆ X j, D.ncard ≤ k ∧ ∀ i, u i (X j \ D) ≤ u i (X i)

theorem UniformEF.ef {k : ℕ} {X : I → Set G} (h : UniformEF k u X) : EF k u X := by
  intro i j
  obtain ⟨D, hd, hk, he⟩ := h j
  exact ⟨D, hd, hk, he i⟩

variable [Finite I] [Finite G]

private lemma embed (h : Nat.card I ≤ Nat.card G) : Nonempty (I ↪ G) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite G
  apply Embedding.nonempty_of_card_le
  simpa only [Nat.card_eq_fintype_card] using h

/-- Each pool item can be left unused without changing singleton values or
moving anyone whose initial item is outside the pool. -/
private def Pool (u : I → Set G → R) (f : I → G) (P : Set G) : Prop :=
  ∀ x ∈ P, ∃ g : I → G, Injective g ∧ x ∉ range g ∧
    (∀ i, u i {g i} = u i {f i}) ∧ ∀ i, f i ∉ P → g i = f i

private lemma pool_exists (u : I → Set G → R) (h : Nat.card I ≤ Nat.card G) :
    ∃ (f : I → G) (P : Set G), Injective f ∧ Pᶜ ⊆ range f ∧
      (∀ x ∈ P, ∀ i, u i {x} ≤ u i {f i}) ∧
      ∀ x ∈ P, ∀ i, f i ∉ P → u i {x} < u i {f i} := by
  classical
  obtain ⟨e⟩ := embed h
  obtain ⟨f, hf, hm⟩ := Set.Finite.exists_maximalFor
    (fun f : I → G ↦ fun i ↦ u i {f i}) {f | Injective f} (by toFinite_tac) ⟨e, e.injective⟩
  change Injective f at hf
  obtain ⟨P, hp, hn⟩ := Set.Finite.exists_maximalFor id
    {P | Pool u f P} (by toFinite_tac) ⟨∅, by simp [Pool]⟩
  change Pool u f P at hp
  have add (x : G) (g : I → G) (hg : Injective g) (hx : x ∉ range g)
      (he : ∀ i, u i {g i} = u i {f i}) (ho : ∀ i, f i ∉ insert x P → g i = f i) :
      x ∈ P := by
    have hi : Pool u f (insert x P) := by
      rintro y (rfl | hy)
      · exact ⟨g, hg, hx, he, ho⟩
      obtain ⟨l, hl, hy', hv, hw⟩ := hp y hy
      exact ⟨l, hl, hy', hv, fun i h' ↦ hw i (fun hh ↦ h' (Or.inr hh))⟩
    exact (show insert x P ⊆ P from hn hi (subset_insert x P)) (mem_insert x P)
  have swap (x : G) (hx : x ∈ P) (i : I) (hi : u i {f i} ≤ u i {x}) :
      u i {x} ≤ u i {f i} ∧ f i ∈ P := by
    obtain ⟨g, hg, hmiss, he, ho⟩ := hp x hx
    let l := update g i x
    have hl : Injective l := by
      intro j k hj
      have hn' : ∀ t, g t ≠ x := fun t h' ↦ hmiss ⟨t, h'⟩
      unfold l at hj
      simp only [update_apply] at hj
      split_ifs at hj <;> grind [Injective]
    have hv : ∀ j, u j {f j} ≤ u j {l j} := by
      intro j
      by_cases hj : j = i
      · subst j; simpa [l]
      · simp [l, hj, he]
    have hw := hm (j := l) hl hv i
    change u i {l i} ≤ u i {f i} at hw
    refine ⟨by simpa [l] using hw, ?_⟩
    by_contra hn'
    apply hn'
    apply add (f i) l hl
    · rintro ⟨j, hj⟩
      have hgi := ho i hn'
      by_cases hji : j = i
      · subst j; simp only [l, update_self] at hj; exact hn' (hj ▸ hx)
      · simp [l, hji] at hj; exact hji (hg (hj.trans hgi.symm))
    · intro j
      exact le_antisymm (hm (j := l) hl hv j) (hv j)
    · intro j hj
      have hji : j ≠ i := by rintro rfl; exact hj (mem_insert _ _)
      simpa [l, hji] using ho j (fun h' ↦ hj (Or.inr h'))
  refine ⟨f, P, hf, ?_, ?_, ?_⟩
  · intro x hx
    exact Classical.byContradiction fun h' ↦ hx (add x f hf h' (fun _ ↦ rfl) (fun _ _ ↦ rfl))
  · intro x hx i
    exact le_of_not_gt fun hi ↦ hi.not_ge (swap x hx i hi.le).1
  · intro x hx i hi
    exact lt_of_not_ge fun h' ↦ hi (swap x hx i h').2

private lemma extend [Nonempty I] (hu : ∀ i, StrictMono (u i)) {Z : I → Set G}
    (hz : Feasible Z) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ ∀ i, u i (Z i) ≤ u i (X i) := by
  classical
  let W := fun X : I → Set G ↦ fun i ↦ u i (X i)
  obtain ⟨X, ⟨hx, he⟩, hm⟩ := Set.Finite.exists_maximalFor W
    {X | Feasible X ∧ W Z ≤ W X} (by toFinite_tac) ⟨Z, hz, le_rfl⟩
  have hp : Efficient u X := fun Y hy h ↦ hm (j := Y) ⟨hy, le_trans he h⟩ h
  refine ⟨X, hx, ?_, hp, he⟩
  intro x
  by_contra! hn
  obtain ⟨i⟩ := ‹Nonempty I›
  let Y := update X i (insert x (X i))
  have hy : Feasible Y := by
    unfold Feasible Y at *
    simp only [update_apply]
    intro j k y hj hk
    split_ifs at hj hk <;> grind
  have hi := hu i (ssubset_insert (hn i))
  have h : ∀ j, u j (X j) ≤ u j (Y j) := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [Y] using hi.le
    · simp [Y, hj]
  exact hi.not_ge (by simpa [Y] using hp Y hy h i)

private lemma large {X : I → Set G} (hx : Feasible X) (hne : ∀ i, (X i).Nonempty)
    {k : ℕ} (hm : Nat.card G ≤ Nat.card I + k) {j : I} (hj : k < (X j).ncard) :
    (X j).ncard = k + 1 ∧ ∃ r : I → G, Injective r ∧ ∀ i, i ≠ j → X i = {r i} := by
  choose r hr using hne
  have hin : Injective r := fun i l he ↦ hx (hr i) (he.symm ▸ hr l)
  let L : Set I := {j}ᶜ
  have hc : L.ncard + 1 = Nat.card I := by
    have := ncard_add_ncard_compl ({j} : Set I)
    simpa [L, add_comm] using this
  have sub : r '' L ⊆ (X j)ᶜ := by
    rintro _ ⟨i,hi,rfl⟩ hh
    exact hi (hx (hr i) hh)
  have ht := ncard_le_ncard sub
  have he := ncard_image_of_injective L hin
  have := ncard_add_ncard_compl (X j)
  have eq := eq_of_subset_of_ncard_le sub (by omega)
  refine ⟨by omega, r, hin, ?_⟩
  intro i hi
  refine Subset.antisymm (fun x h ↦ ?_) (singleton_subset_iff.mpr (hr i))
  have h' : x ∈ (X j)ᶜ := fun he ↦ hi (hx h he)
  rw [← eq] at h'
  obtain ⟨l, _, rfl⟩ := h'
  rw [hx (hr l) h]
  rfl

omit [Finite I] [Finite G] in
private lemma small_bundle (hu : ∀ i, StrictMono (u i)) (X : I → Set G) (j : I)
    {k : ℕ} (h : (X j).ncard ≤ k) :
    ∃ D ⊆ X j, D.ncard ≤ k ∧ ∀ i, u i (X j \ D) ≤ u i (X i) := by
  refine ⟨X j, Subset.rfl, h, fun i ↦ ?_⟩
  rw [sdiff_self]
  exact (hu i).monotone (empty_subset _)

/-- With k extra goods, each bundle of size k+1 contains an item no agent
prefers to their own bundle. This remains true after Pareto improvements. -/
theorem few [Nonempty I] (hu : ∀ i, StrictMono (u i)) {k : ℕ} (hk : 0 < k)
    (hn : Nat.card I ≤ Nat.card G) (hm : Nat.card G ≤ Nat.card I + k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  obtain ⟨f, P, hf, hr, hw, hs⟩ := pool_exists u hn
  let F := f ⁻¹' P
  have hz : Feasible (fun i ↦ {f i}) := by
    intro i j x hi hj
    exact hf ((show x = f i from hi).symm.trans hj)
  obtain ⟨X, hx, hall, hp, hbase⟩ := extend hu hz
  have hne (i) : (X i).Nonempty := by
    by_contra hh
    have hi := hbase i
    rw [not_nonempty_iff_eq_empty.mp hh] at hi
    exact (hu i empty_ssubset_singleton).not_ge hi
  refine ⟨X, hx, hall, hp, fun j ↦ ?_⟩
  by_cases hj : (X j).ncard ≤ k
  · exact small_bundle hu X j hj
  obtain ⟨hsize, r, hin, hsing⟩ := large hx hne hm (lt_of_not_ge hj)
  have hpool : (X j ∩ P).Nonempty := by
    by_contra hno
    let L := Fᶜ \ {j}
    have sub : X j ∪ r '' L ⊆ Pᶜ := by
      rintro x (hx' | ⟨l,hl,rfl⟩)
      · exact fun h ↦ hno ⟨x,hx',h⟩
      intro ht
      have hlj : l ≠ j := hl.2
      have hv' := hbase l
      rw [hsing l hlj] at hv'
      exact (hs _ ht l hl.1).not_ge hv'
    have hd : Disjoint (X j) (r '' L) := by
      rw [Set.disjoint_left]
      rintro _ h ⟨l,hl,rfl⟩
      have hl' : l ≠ j := hl.2
      exact hl' (hx (by rw [hsing l hl']; exact mem_singleton _) h)
    have hcard := ncard_le_ncard sub
    rw [ncard_union_eq hd, ncard_image_of_injective _ hin] at hcard
    have heq : (Fᶜ).ncard = Pᶜ.ncard := ncard_preimage_of_injective_subset_range hf hr
    have hl : Fᶜ.ncard ≤ L.ncard + 1 := by
      simpa [L] using ncard_le_ncard_sdiff_add_ncard Fᶜ {j}
    omega
  obtain ⟨x, hx', ht⟩ := hpool
  refine ⟨X j \ {x}, sdiff_subset, ?_, fun i ↦ ?_⟩
  · rw [ncard_sdiff_singleton_of_mem hx', hsize]; omega
  · exact ((hu i).monotone (show X j \ (X j \ {x}) ⊆ {x} by grind)).trans
      ((hw x ht i).trans (hbase i))

/-- When goods are scarce, start by assigning them to distinct recipients.
Every Pareto improvement must keep all these recipients nonempty. -/
theorem few_goods [Nonempty I] (hu : ∀ i, StrictMono (u i)) {k : ℕ} (hk : 0 < k)
    (hm : Nat.card G ≤ Nat.card I + k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  rcases le_total (Nat.card I) (Nat.card G) with h | h
  · exact few hu hk h hm
  obtain ⟨e⟩ := embed h
  let Z := fun i ↦ {x | e x = i}
  have hz : Feasible Z := fun _ _ _ hi hj ↦ Eq.trans (Eq.symm hi) hj
  obtain ⟨X, hx, hall, hp, hv⟩ := extend hu hz
  have hn (x : G) : (X (e x)).Nonempty := by
    by_contra he
    have hl := hv (e x)
    rw [not_nonempty_iff_eq_empty.mp he] at hl
    have hsub : ∅ ⊂ Z (e x) := ⟨empty_subset _, fun h' ↦ h' (show x ∈ Z (e x) from rfl)⟩
    exact (hu _ hsub).not_ge hl
  choose r hr using hn
  have hin : Injective r := fun x y h' ↦ e.injective (hx (hr x) (h'.symm ▸ hr y))
  have hs : range r = univ := eq_of_subset_of_ncard_le (subset_univ _)
    (by rw [ncard_range_of_injective hin, ncard_univ])
  refine ⟨X, hx, hall, hp, fun j ↦ small_bundle hu X j (le_trans ?_ hk)⟩
  apply (ncard_le_one (by toFinite_tac)).mpr
  intro x hx' y hy'
  obtain ⟨a,rfl⟩ : x ∈ range r := hs.symm ▸ mem_univ x
  obtain ⟨b,rfl⟩ : y ∈ range r := hs.symm ▸ mem_univ y
  exact congrArg r (e.injective ((hx (hr a) hx').trans (hx hy' (hr b))))

theorem ef1_po [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G ≤ Nat.card I + 1) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ EF 1 u X := by
  obtain ⟨X, hx, ha, hp, he⟩ := few_goods hu (by omega : 0 < 1) hm
  exact ⟨X, hx, ha, hp, he.ef⟩


/-- A sufficient certificate with no bound on the total number of goods.
Everyone weakly prefers their starting bundle to the entire residual pool.
Each strict preference forces a distinct good outside the pool. -/
theorem residual [Nonempty I] (hu : ∀ i, StrictMono (u i)) {k : ℕ}
    {Z : I → Set G} (hz : Feasible Z) (P : Set G)
    (hw : ∀ i, u i P ≤ u i (Z i))
    (hc : Pᶜ.ncard + 1 ≤ {i | u i P < u i (Z i)}.ncard + k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  obtain ⟨X, hx, ha, hp, hv⟩ := extend hu hz
  let S := {i | u i P < u i (Z i)}
  have hn : ∀ i ∈ S, ∃ x, x ∈ X i ∧ x ∉ P := by
    intro i hi
    by_contra! he
    exact (show u i P < u i (Z i) from hi).not_ge ((hv i).trans ((hu i).monotone he))
  refine ⟨X, hx, ha, hp, fun j ↦ ⟨X j \ P, sdiff_subset, ?_, fun i ↦ ?_⟩⟩
  · have hb : (S \ {j}).ncard ≤ (Pᶜ \ (X j \ P)).ncard := by
      let L := S \ {j}
      have pick (i : L) := hn i.val i.property.1
      choose r hr using pick
      have hin : Injective r := by
        intro i l he
        apply Subtype.ext
        exact hx (hr i).1 (he.symm ▸ (hr l).1)
      have sub : range r ⊆ Pᶜ \ (X j \ P) := by
        rintro x ⟨i,rfl⟩
        exact ⟨(hr i).2, fun h ↦ i.property.2 (hx (hr i).1 h.1)⟩
      have ht := ncard_le_ncard sub
      rw [ncard_range_of_injective hin, Nat.card_coe_set_eq] at ht
      exact ht
    have hd := ncard_sdiff_add_ncard_of_subset (show X j \ P ⊆ Pᶜ from fun _ h ↦ h.2)
    have he : S.ncard ≤ (S \ {j}).ncard + 1 := by
      simpa using ncard_le_ncard_sdiff_add_ncard S {j}
    change Pᶜ.ncard + 1 ≤ S.ncard + k at hc
    omega
  · exact ((hu i).monotone (show X j \ (X j \ P) ⊆ P by grind)).trans
      ((hw i).trans (hv i))

end FairMany
