module

public import LeanSmallProblems.FairFlowRange

/-! Passing from individual goods to an entire integer matrix. The diagonal
counts the central goods kept at home. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}

def Counts (D : I → PairBlock G k) (U : I → Set G) (q : I → I → ℕ) : Prop :=
  ∀ i j, ((D i).center ∩ U j).ncard = q i j

variable [Fintype I] {q : I → I → ℕ}

def AllowedAt (k : ℕ) (a : I) (q : I → I → ℕ) (l : ℕ) : Prop :=
  (∀ i, ∑ j, q i j = 2 * k + 1) ∧ (∑ i, q i a) = q a a ∧ q a a + 2 ≤ 2 * k + 1 ∧
  ∀ j, j ≠ a →
    ((∑ i, q i j) = q j j ∨ q j j = 2 * k + 1) ∧
    q a a + (∑ i, q i j) ≤ 4 * k + 1 ∧
    ((∑ i, q i j) ≤ 2 * k - 1 →
      2 * k + 2 ≤ (∑ i, q i j) + l ∨
      ((l = 0 → (∑ i, q i j) + 2 ≤ 2 * k) ∧ (∑ i, q i j) + 2 * q a a ≤ 4 * k))

abbrev Allowed (k : ℕ) (a : I) (q : I → I → ℕ) := AllowedAt k a q 0

variable [Finite G]

lemma Network.rows (u : Network D a U) (c : Counts D U q) (i : I) :
    ∑ j, q i j = 2 * k + 1 := by
  have eq : (⋃ j, (D i).center ∩ U j) = (D i).center := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) ?_
    intro x h
    obtain ⟨j,t⟩ := u.full.2 x
    exact mem_iUnion.mpr ⟨j,h,t⟩
  have n := congrArg Set.ncard eq
  rw [ncard_iUnion_of_finite (fun j ↦ toFinite ((D i).center ∩ U j)) (fun _ _ ne ↦
    disjoint_left.mpr fun _ s t ↦ ne (u.full.1 s.2 t.2)),finsum_eq_sum_of_fintype,
    center_size] at n
  simpa only [c i] using n

omit [Fintype I] in
lemma Network.diag (u : Network D a U) (c : Counts D U q) (i : I) :
    ((D i).M ∩ U i).ncard = 2 * k + 2 + q i i := by
  let W := (D i).W true ∪ (D i).W false
  have eq : (D i).M ∩ U i = W ∪ ((D i).center ∩ U i) := by
    have w := union_subset (u.wings i true) (u.wings i false)
    have m := union_subset ((D i).sub true) ((D i).sub false)
    ext x
    simp only [W,center,mem_inter_iff,mem_union,mem_sdiff]
    exact ⟨fun h ↦ or_iff_not_imp_left.mpr fun n ↦ ⟨⟨h.1,n⟩,h.2⟩,
      fun h ↦ h.elim (fun t ↦ ⟨m t,w t⟩) (fun t ↦ ⟨t.1.1,t.2⟩)⟩
  have dis : Disjoint W ((D i).center ∩ U i) :=
    disjoint_left.mpr fun _ h t ↦ t.1.2 h
  rw [eq,ncard_union_eq dis,c]
  unfold W
  rw [ncard_union_eq (show Disjoint
    ((D i).W true) ((D i).W false) from (D i).apart true),small,small]
  omega

lemma Network.column (u : Network D a U) (d : Family D) (c : Counts D U q) (j : I) :
    (U j \ {(D a).z}).ncard = 2 * k + 2 + ∑ i, q i j := by
  let V (i : I) := (D i).M ∩ U j
  have eq : U j \ {(D a).z} = ⋃ i, V i := by
    refine Subset.antisymm ?_ (iUnion_subset fun i _ h ↦ ⟨h.2,fun e ↦
      (D i).outside (((mem_singleton_iff.mp e).trans (d.common a i)) ▸ h.1)⟩)
    intro x h
    obtain ⟨i,t⟩ := (d.cover a x).resolve_left h.2
    exact mem_iUnion.mpr ⟨i,t,h.1⟩
  have other (i : I) (ne : i ≠ j) : (V i).ncard = q i j := by
    rw [← c]
    have : V i = (D i).center ∩ U j := Subset.antisymm
      (fun _ h ↦ ⟨u.central i ⟨h.1,fun t ↦ ne (u.full.1 t h.2)⟩,h.2⟩)
      (fun _ h ↦ ⟨h.1.1,h.2⟩)
    rw [this]
  classical
  rw [eq,ncard_iUnion_of_finite (fun _ ↦ toFinite _) (fun _ _ ne ↦
    (d.apart ne).mono inter_subset_left inter_subset_left),finsum_eq_sum_of_fintype,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun i ↦ q i j) (Finset.mem_univ j)]
  have diag : (V j).ncard = 2 * k + 2 + q j j := u.diag c j
  rw [Finset.sum_congr (s₂ := Finset.univ.erase j) rfl
    (fun i hi ↦ other i (Finset.mem_erase.mp hi).1),diag]
  omega

lemma Network.translate {l : ℕ} (u : Network D a U) (d : Family D) (c : Counts D U q)
    (hk : 0 < k) : ValidAt D a U l ↔ AllowedAt k a q l := by
  have col := u.column d c a
  rw [ncard_sdiff_singleton_of_mem u.token] at col
  have pos := ncard_pos (toFinite (U a)) |>.mpr ⟨_,u.token⟩
  have home : U a ⊆ insert (D a).z (D a).M ↔ (∑ i, q i a) = q a a := by
    have sub : (D a).M ∩ U a ⊆ U a \ {(D a).z} := fun _ h ↦
      ⟨h.2,fun e ↦ (D a).outside ((mem_singleton_iff.mp e) ▸ h.1)⟩
    have t := u.diag c a
    constructor
    · intro h
      have r : U a \ {(D a).z} ⊆ (D a).M ∩ U a :=
        fun _ x ↦ ⟨(mem_insert_iff.mp (h x.1)).resolve_left x.2,x.1⟩
      have := congrArg Set.ncard (Subset.antisymm sub r)
      rw [ncard_sdiff_singleton_of_mem u.token] at this
      omega
    intro h x y
    by_cases e : x = (D a).z
    · exact .inl e
    have eq := eq_of_subset_of_ncard_le sub (by rw [ncard_sdiff_singleton_of_mem u.token]; omega)
    exact .inr ((eq.symm.subset ⟨y,e⟩).1)
  have other (g) (n : g ≠ a) :
      (U g).ncard = 2 * k + 2 + ∑ i, q i g := by
    have no : (D a).z ∉ U g := fun t ↦ n (u.full.1 t u.token)
    simpa only [sdiff_singleton_eq_self no] using u.column d c g
  have pure (g) (n : g ≠ a) : (U g ⊆ (D g).M ∨ (D g).M ⊆ U g) ↔
      ((∑ i, q i g) = q g g ∨ q g g = 2 * k + 1) := by
    have t := u.diag c g
    have := other g n
    have := (D g).size
    constructor
    · rintro (h|h)
      · rw [inter_eq_self_of_subset_right h] at t; omega
      rw [inter_eq_self_of_subset_left h] at t; omega
    rintro (h|h)
    · have eq : (D g).M ∩ U g = U g := eq_of_subset_of_ncard_le inter_subset_right (by omega)
      exact .inl (eq.symm.subset.trans inter_subset_left)
    have eq : (D g).M ∩ U g = (D g).M := eq_of_subset_of_ncard_le inter_subset_left (by omega)
    exact .inr (eq.symm.subset.trans inter_subset_right)
  constructor
  · intro v
    have := v.small
    have e := home.mp v.home
    refine ⟨u.rows c,e,by omega,fun g n ↦ ?_⟩
    have := other g n
    have := v.bound g n
    have := v.thin g n
    exact ⟨(pure g n).mp (v.pure g n),by omega,by omega⟩
  rintro ⟨_,h,s,t⟩
  refine ⟨home.mpr h,by omega,fun g n ↦ (pure g n).mpr (t g n).1,?_,?_⟩
  · intro g n
    have := other g n
    have := (t g n).2.1
    omega
  intro g n
  have := other g n
  have := (t g n).2.2
  omega

end FairMany.PairBlock
