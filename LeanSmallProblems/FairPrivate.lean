module

public import LeanSmallProblems.FairDisagreement

/-! One personalized i-to-q exception for each comparison, in addition
to k exceptional goods for i. Named goods need not be distinct. -/

@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  [Nonempty I] {u : I → Set G → R} {k : ℕ}

omit [Finite I] [Nonempty I] in
lemma Growing.claim_avoiding {Y : I → Set G} {i : I}
    (bad : Fails u Y k (Y i)) {E : Set G}
    (small : E.ncard ≤ k) (hu : ∀ l, StrictMono (u l)) :
    ∃ q A, Claim u Y k i q A ∧ Disjoint A E := by
  have := fail_large hu bad
  have := ncard_le_ncard (inter_subset_right (s := Y i) (t := E))
  obtain ⟨D,sub,a,c⟩ := exists_subsuperset_card_eq
    (inter_subset_left (s := Y i) (t := E)) (by omega : (Y i ∩ E).ncard ≤ k) (by omega)
  have n : ¬ Safe u Y (Y i \ D) := fun g ↦ bad ⟨D,a,c.le,g⟩
  unfold Safe at n
  push Not at n
  obtain ⟨q,g⟩ := n
  have ne : i ≠ q := by rintro rfl; exact g.not_ge ((hu _).monotone sdiff_subset)
  have := ncard_sdiff_add_ncard_of_subset a
  exact ⟨q,_,⟨ne,sdiff_subset,by omega,g⟩,
    disjoint_left.mpr (fun _ h e ↦ h.2 (sub ⟨h.1,e⟩))⟩

/-- A family of small covers for the comparisons against an owner's
row. A cover may depend on all the packages simultaneously. -/
theorem cover_disagreements (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (v : I → Set G → L) (ord : ∀ l A B, u l A ≤ u l B ↔ v l A ≤ v l B)
    (hit : ∀ Y, Partitioned Y → Paid u k Y → ∀ i, ∃ E : Set G, E.ncard ≤ k ∧
      ∀ q, i ≠ q → v i (Y q) < v q (Y q) → ∀ A ⊆ Y i, v i A < v q A →
        (A ∩ E).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨Y,part,_,pay,i,bad,all⟩ := uniform_gaps hu hk v ord no
  obtain ⟨E,c,t⟩ := hit Y part pay i
  obtain ⟨q,A,h,d⟩ := claim_avoiding bad c hu
  have strict : StrictMono (v i) :=
    fun _ _ p ↦ lt_of_not_ge fun g ↦ (hu i p).not_ge ((ord _ _ _).mpr g)
  obtain ⟨a,b⟩ := (all q A h).both strict hk
  obtain ⟨_,x,y⟩ := t q h.1 b A h.2.1 a
  exact disjoint_left.mp d x y

/-- Charge each relevant holder outside the owner's package to one of
their goods in H. Each such good can pay for one private exception. -/
theorem personal_cover (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (v : I → Set G → L) (ord : ∀ l A B, u l A ≤ u l B ↔ v l A ≤ v l B)
    (H : I → Set G) (cap : ∀ i, (H i).ncard ≤ k)
    (P : I → I → Set G) (one : ∀ i q, (P i q).ncard ≤ 1)
    (loc : ∀ i q, i ≠ q → ∀ A, v i A < v q A → (A ∩ (H i ∪ P i q)).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  apply cover_disagreements hu hk v ord
  intro Y part _ i
  choose owner hold using part.2
  let f (x : G) : G :=
    if owner x = i then x
    else if a : (P i (owner x)).Nonempty then a.choose else x
  have unique (q) (x y) (a : x ∈ P i q) (b : y ∈ P i q) : x = y :=
    ncard_le_one_iff_subsingleton.mp (one i q) a b
  refine ⟨f '' H i,le_trans ncard_image_le (cap i),?_⟩
  intro q ne pay A sub gain
  obtain ⟨x,a,h|p⟩ := loc i q ne A gain
  · have e : owner x = i := part.1 (hold x) (sub a)
    exact ⟨x,a,x,h,by simp [f,e]⟩
  obtain ⟨y,b,g|r⟩ := loc i q ne (Y q) pay
  · have e : owner y = q := part.1 (hold y) b
    have z : (P i q).Nonempty := ⟨x,p⟩
    refine ⟨x,a,y,g,?_⟩
    simpa [f,e,ne.symm,z] using unique q _ _ z.choose_spec p
  have eq := unique q x y p r
  exact False.elim (ne (part.1 (eq ▸ sub a : y ∈ Y i) b))

/-- Agent i may discount on a personal set of k goods and increase
values on one other personal good. On packages subject to both, either
direction is allowed. All changes must preserve strict monotonicity. -/
theorem signed_private (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (w : Set G → R) (H P : I → Set G)
    (cap : ∀ i, (H i).ncard ≤ k) (one : ∀ i, (P i).ncard ≤ 1)
    (lower : ∀ i A, u i A < w A → (A ∩ H i).Nonempty)
    (upper : ∀ i A, w A < u i A → (A ∩ P i).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply personal_cover hu hk u (fun _ _ _ ↦ Iff.rfl) H cap (fun _ q ↦ P q) (fun _ ↦ one)
  intro i q _ A a
  rcases lt_or_ge (u i A) (w A) with g|g
  · obtain ⟨x,h,p⟩ := lower i A g
    exact ⟨x,h,.inl p⟩
  obtain ⟨x,h,p⟩ := upper q A (g.trans_lt a)
  exact ⟨x,h,.inr p⟩

end FairMany
