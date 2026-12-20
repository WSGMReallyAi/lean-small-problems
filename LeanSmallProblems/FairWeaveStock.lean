module

public import LeanSmallProblems.FairAffineArity

/-! Combining certified bundles even when they come from different
Pareto points. The remaining agents choose from a common stock. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {F Y : I → Set G} {k d t r : ℕ}

def high (u : I → Set G → R) (i : I) (A : Set G) (t : ℕ) :=
  ∀ B : Set G, B.ncard ≤ t → u i B < u i A

/-- The number of extra items outside j includes the payment of
every other protected participant. -/
lemma ledger (p : Feasible Y) (l : live Y = univ)
    {S : Set I} (h : ∀ i ∈ S, t < (Y i).ncard) (j : I) :
    (Y j).ncard + (Nat.card I - 1) + (S \ {j}).ncard * t ≤ Nat.card G := by
  classical
  let := Fintype.ofFinite I
  let A := S \ {j}
  have low (i) : (if i = j then (Y j).ncard else 1) +
      (if i ∈ A then t else 0) ≤ (Y i).ncard := by
    by_cases e : i = j
    · subst i; simp [A]
    rw [ite_eq_right_iff.mpr (fun f ↦ False.elim (e f))]
    split
    · rename_i b
      have := h i b.1
      omega
    have v := (ncard_pos (toFinite _)).mpr (show (Y i).Nonempty from
      show i ∈ live Y by rw [l]; trivial)
    omega
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ low i)
  have z' := z.trans (show (∑ i, (Y i).ncard) ≤ Nat.card G by
    rw [p.sum_sizes]; exact ncard_le_card _)
  have f : (∑ i : I, if i = j then (Y j).ncard else 1) =
      (Y j).ncard + (Nat.card I - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have eq : (∑ i ∈ Finset.univ.erase j, if i = j then (Y j).ncard else 1) =
        ∑ _i ∈ Finset.univ.erase j, 1 := Finset.sum_congr rfl fun i h ↦
          by simp [(Finset.mem_erase.mp h).1]
    rw [eq]; simp [Nat.card_eq_fintype_card]
  rw [Finset.sum_add_distrib,f,← Finset.sum_filter] at z'
  have eq : (Finset.univ.filter fun i ↦ i ∈ A) = A.toFinset := by ext; simp
  rw [eq,Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card'] at z'
  exact z'

lemma bill (p : Partitioned Y) (l : live Y = univ)
    {S : Set I} (h : ∀ i ∈ S, t < (Y i).ncard) (j : I) :
    (Y j).ncard + (Nat.card I - 1) + (S.ncard - 1) * t ≤ Nat.card G := by
  have le : S.ncard - 1 ≤ (S \ {j}).ncard := by
    have := ncard_le_ncard_sdiff_add_ncard S {j}
    rw [ncard_singleton] at this
    omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right t le) _).trans (ledger p.1 l h j)

lemma join_stock (m : ∀ i, StrictMono (u i)) (alloc : Feasible F)
    (size : Nat.card G = Nat.card I + k + d) (pos : 0 < r)
    (cost : used F + (Nat.card I - (live F).ncard - 1) * r ≤ k) :
    ∃ Z V, Feasible Z ∧ live Z = univ ∧ (∀ i ∈ live F, Z i = F i) ∧
      Nat.card G ≤ V.ncard + k ∧ (∀ i ∉ live F, ∀ A ⊆ V, A.ncard ≤ r → u i A ≤ u i (Z i)) ∧
        V ⊆ (⋃ i, F i)ᶜ := by
  classical
  by_cases all : live F = univ
  · exact ⟨F,(⋃ i, F i)ᶜ,alloc,all,fun _ _ ↦ rfl,by rw [ncard_compl]; unfold used at cost; omega,
      (fun i no ↦ False.elim (no (by rw [all]; trivial))),Subset.rfl⟩
  obtain ⟨b,off⟩ := not_forall.mp (fun h ↦ all (eq_univ_of_forall h))
  let U := (⋃ i, F i)ᶜ
  have us : U.ncard = Nat.card G - used F := by unfold U used; rw [ncard_compl]
  let S := (live F)ᶜ \ {b}
  have eq : S.ncard = Nat.card I - (live F).ncard - 1 := by
    unfold S
    rw [ncard_sdiff_singleton_of_mem (show b ∈ (live F)ᶜ from off),ncard_compl]
  obtain ⟨W,V,v,e,w,g,_,_,safe⟩ := serial_stock m S U (L := r) (by rw [eq,us]; omega)
  rw [eq,us] at e
  have np : 0 < Nat.card I := Nat.card_pos_iff.mpr ⟨⟨b⟩,inferInstance⟩
  let Z i := if i ∈ live F then F i else if i = b then V else W i
  have old (i) (h : i ∈ live F) : Z i = F i := by simp [Z,h]
  have out (i) (a : i ∉ live F) (b' : i ≠ b) := safe i ⟨a,b'⟩
  refine ⟨Z,V,?_,?_,old,by omega,?_,v⟩
  · intro i j x a c
    have sep (q) (p : x ∈ F q) : x ∉ U := fun e ↦ e (mem_iUnion.mpr ⟨q,p⟩)
    have p (q) : x ∈ W q → x ∈ U ∧ x ∉ V := fun f ↦ g q f
    have r : x ∈ V → x ∈ U := fun f ↦ v f
    unfold Z at a c
    split_ifs at a c <;> grind [Feasible]
  · apply eq_univ_of_forall
    intro i
    by_cases a : i ∈ live F
    · change (Z i).Nonempty
      rw [old i a]; exact a
    change (Z i).Nonempty
    rw [← ncard_pos (toFinite _)]
    by_cases ib : i = b
    · subst i; simp [Z,off]; omega
    simpa [Z,a,ib,(out i a ib).1] using pos
  intro i a A y l
  by_cases ib : i = b
  · simpa [Z,a,ib,off] using (m i).monotone y
  simpa [Z,a,ib] using (out i a ib).2.1 A y l

/-- Any number of protected bundles may be borrowed from unrelated
allocations. The inequalities separate the cost from the guaranteed
minimum number of goods that the protected agents must retain. -/
theorem weave [Nonempty I] (m : ∀ i, StrictMono (u i)) (alloc : Feasible F)
    (hi : ∀ i ∈ live F, high u i (F i) t)
    (size : Nat.card G = Nat.card I + k + d) (pos : 0 < r) (rt : r ≤ t)
    (cost : used F + (Nat.card I - (live F).ncard - 1) * r ≤ k)
    (pay : d + 1 ≤ ((live F).ncard - 1) * t + r) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y ∧
      ∀ i ∈ live F, u i (F i) ≤ u i (Y i) := by
  obtain ⟨Z,V,z,l,h,c,s,_⟩ := join_stock m alloc size pos cost
  obtain ⟨Y,y,e,v,b⟩ := extend_face m z (by rw [l]; exact univ_nonempty)
  have gain (i) (f : i ∈ live F) : u i (F i) ≤ u i (Y i) := (h i f) ▸ b i
  have low (i) (f : i ∈ live F) : t < (Y i).ncard :=
    lt_of_not_ge fun q ↦ (hi i f (Y i) q).not_ge (gain i f)
  refine ⟨Y,y,e,fun j ↦ ?_,gain⟩
  have num := bill y (v.trans l) low j
  have room : (Y j).ncard - k ≤ (Y j ∩ V).ncard := by
    have f := ncard_le_ncard (show Y j \ V ⊆ Vᶜ from fun _ p ↦ p.2)
    rw [ncard_compl] at f
    have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) V
    omega
  obtain ⟨A,p,q⟩ := exists_subset_card_eq room
  refine ⟨Y j \ A,sdiff_subset,?_,fun i ↦ ?_⟩
  · rw [ncard_sdiff (p.trans inter_subset_left),q]; omega
  have safe : u i A ≤ u i (Y i) := by
    by_cases h : i ∈ live F
    · exact (hi i h A (by omega)).le.trans (gain i h)
    exact (s i h A (p.trans inter_subset_right) (by omega)).trans (b i)
  exact ((m i).monotone (show Y j \ (Y j \ A) ⊆ A by grind)).trans safe

end FairMany.Weave
