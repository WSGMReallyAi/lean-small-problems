module

public import LeanSmallProblems.FairColors

/-! Single-item certificates allowing arbitrarily many ties. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z : I → Set G} {k d : ℕ}

/-- A strict surplus of agents above all individual goods off H suffices.
No conditions on the sizes of the reference bundles. -/
theorem warm_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (hz : Feasible Z)
    (ne : ∀ i, (Z i).Nonempty) (H : Set G) (S : Set I)
    (warm : ∀ i, Warm u H i (Z i)) (hot : ∀ i ∈ S, Hot u H i (Z i))
    (room : H.ncard + d < S.ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨Y,hy,full,po,v⟩ := extend hu hz
  have non (i) : (Y i).Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    (hu i (empty_ssubset.mpr (ne i))).not_ge (by rw [← e]; exact v i)
  have weak (x) (a : x ∉ H) (i) := (warm i x a).trans (v i)
  refine ⟨Y,⟨hy,full⟩,po,fun j ↦ ?_⟩
  by_contra bad
  have w := weight_bound hy H Sᶜ non (fun i a x b eq ↦
    (hot i (not_not.mp a) x b).not_ge (by rw [← eq]; exact v i)) j
  rw [compl_compl] at w
  have := fail_two hu weak bad (by omega) hk
  omega

/-- Outside H, every agent weakly prefers their matched singleton.
Only members of S must be strictly above every such singleton. -/
theorem tied_matching (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (f : I → G) (inj : Injective f)
    (H : Set G) (S : Set I) (warm : ∀ i, Warm u H i {f i})
    (hot : ∀ i ∈ S, Hot u H i {f i}) (budget : H.ncard < k + S.ncard)
    (room : H.ncard + d < Nat.card I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases small : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨Y,h,a,po,t⟩ := extra_goods hk small hu
    exact ⟨Y,⟨h,a⟩,po,t⟩
  let b := Nat.card G - (Nat.card I + k)
  have e : Nat.card G = Nat.card I + k + b := by unfold b; omega
  let Z (i) := ({f i} : Set G)
  have hz : Feasible Z := fun _ _ _ a c ↦
    inj ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp c))
  have free : Free Z = (range f)ᶜ := by ext; simp [Free,Z,eq_comm]
  have cnt := ncard_add_ncard_compl S
  obtain ⟨D,sub,_,card⟩ := exists_subset_ncard_eq
    (show H.ncard + b + 1 - S.ncard ≤ Sᶜ.ncard by omega)
  obtain ⟨W,hw,v,g,_⟩ := boost hz hu D (by
    rw [free,ncard_compl,ncard_range_of_injective inj]; omega)
  have ne (i) : (W i).Nonempty := ne_empty_iff_nonempty.mp fun z ↦
    (hu i (empty_ssubset.mpr (show (Z i).Nonempty from singleton_nonempty _))).not_ge
      (by rw [← z]; exact v i)
  refine warm_surplus hu hk e.le hw ne H (S ∪ D)
    (fun i x a ↦ (warm i x a).trans (v i)) ?_ ?_
  · rintro i (a|a) x t
    · exact (hot i a x t).trans_le (v i)
    exact (warm i x t).trans_lt (g _ a)
  rw [ncard_union_eq (disjoint_left.mpr fun _ a c ↦ sub c a)]
  omega

/-- Reserve the individually dominant goods H. The other matched agents
need only be tied for first off H. Equality is allowed at d ≤ k. -/
theorem reserved_matching (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (f : I → G) (inj : Injective f)
    (S : Set I) (warm : ∀ i, Warm u (f '' S) i {f i})
    (hot : ∀ i ∈ S, Hot u (f '' S) i {f i}) (room : S.ncard + d ≤ Nat.card I)
    (edge : d ≤ k ∨ S.ncard + d < Nat.card I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases loose : S.ncard + d < Nat.card I
  · exact tied_matching hu hk m f inj _ S warm hot
      (by rw [ncard_image_of_injective _ inj]; omega)
      (by rwa [ncard_image_of_injective _ inj])
  by_cases small : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨Y,h,a,po,t⟩ := extra_goods hk small hu
    exact ⟨Y,⟨h,a⟩,po,t⟩
  let Z (i) := ({f i} : Set G)
  have hz : Feasible Z := fun _ _ _ a c ↦
    inj ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp c))
  have free : Free Z = (range f)ᶜ := by ext; simp [Free,Z,eq_comm]
  obtain ⟨W,hw,v,g,off,ins⟩ := boost hz hu Sᶜ (by
    rw [free,ncard_compl,ncard_compl,ncard_range_of_injective inj]; omega)
  have low (i) : Hot u (f '' S) i (W i) := by
    intro x a
    by_cases t : i ∈ S
    · exact (hot i t x a).trans_le (v i)
    exact (warm i x a).trans_lt (g i t)
  have sizes (i) : (W i).ncard = 1 ∨ (W i).ncard = 2 := by
    by_cases a : i ∈ S
    · left; rw [off i (not_not.mpr a)]; exact ncard_singleton _
    obtain ⟨x,b,c⟩ := ins i a
    right; rw [c,ncard_insert_of_notMem (b i)]; simp [Z]
  have plain (i) (b : i ∈ Big W) (x) (a : x ∈ W i) : x ∉ f '' S := by
    rintro ⟨l,s,rfl⟩
    have e := off l (not_not.mpr s)
    have eq := hw a (show f l ∈ W l by rw [e]; exact mem_singleton _)
    exact b (by rw [eq,e]; exact ncard_singleton _)
  have good : Good u W := by
    have pc (i) (b : i ∈ Big W) :=
      pair_piece (Z := W) (u := u) hu ((sizes i).resolve_left b)
        (fun x a l ↦ low l x (plain i b x a))
    exact ⟨hw,fun i ↦ (ncard_pos (by toFinite_tac)).mp (by have := sizes i; omega),
      fun i b ↦ ((pc i b).2 b).1,fun i b ↦ ((pc i b).2 b).2⟩
  exact color_surplus hu hk (by omega : d ≤ k) m good (fun i ↦ by have := sizes i; omega)
    id (f '' S) (by rw [ncard_image_of_injective _ inj,range_id,ncard_univ]; exact room)
    (fun i _ x a t _ ↦ False.elim ((low i x a).not_ge t))

/-- Distinct representatives of the sets of favorite goods suffice up to
2n+k-1, or 2n+k if n ≤ k. Ties can include the entire set of goods. -/
theorem favorites (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ 2 * Nat.card I + k)
    (edge : Nat.card I ≤ k ∨ Nat.card G < 2 * Nat.card I + k)
    (f : I → G) (inj : Injective f) (top : ∀ i x, u i {x} ≤ u i {f i}) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  reserved_matching (d := Nat.card G - (Nat.card I + k)) hu hk (by omega) f inj ∅
    (fun i x _ ↦ top i x) (by simp) (by rw [ncard_empty]; omega) (by rw [ncard_empty]; omega)

end FairMany
