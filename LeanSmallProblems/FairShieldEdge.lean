module

public import LeanSmallProblems.FairShieldRange

/-! Recover one more good using the penultimate choice. The first
nonvacuous supply level has an exact fixed-population criterion. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I]
  {u : I → Set G → R} {L k d : ℕ}

theorem rescue (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I) (pos : 0 < L)
    (size : Nat.card G + 1 = Nat.card I + k + L)
    (budget : (Nat.card I - 2) * L + (L + 2) / 2 ≤ k + 1) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y ∧ universal k u Y := by
  classical
  let := Fintype.ofFinite I
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨a,b,ne⟩ := exists_pair_ne I
  obtain ⟨Z,V,z,l,h,e,zb,_,_,last⟩ := serial m ne pos (t := (L + 2) / 2)
    (by omega) (by omega) (by omega)
  obtain ⟨D,sub,card,safe⟩ := last n
  obtain ⟨Y,y,po,w,v⟩ := extend_face m z (by rw [l]; exact univ_nonempty)
  have liveY := w.trans l
  have sz : Nat.card G = Nat.card I + (k + L - 1) := by omega
  have test : universal k u Y := by
    intro X x c j O bad
    have big : k < (X j).ncard := by
      by_contra! t
      exact bad ⟨_,Subset.rfl,t,fun i _ ↦ (m i).monotone (by simp)⟩
    by_cases room : (X j).ncard - k ≤ (X j ∩ V).ncard
    · exact h.hit m sz (by omega) v x c j O bad big room
    have all : Vᶜ ⊆ X j := by
      have f := ncard_inter_add_ncard_sdiff_eq_ncard (X j) V
      have eq := eq_of_subset_of_ncard_le (show X j \ V ⊆ Vᶜ from fun _ r ↦ r.2)
        (by rw [ncard_compl]; omega)
      exact eq ▸ (show X j \ V ⊆ X j from sdiff_subset)
    have val := capacity x (i := j) (by rw [c]; trivial)
    rw [c,ncard_univ] at val
    obtain ⟨A,p,t⟩ := exists_subset_card_eq (s := D) (show (X j).ncard - k ≤ D.ncard by omega)
    have aj := p.trans (sub.trans all)
    by_contra! miss
    apply bad
    refine ⟨X j \ A,sdiff_subset,by rw [ncard_sdiff aj,t]; omega,fun i o ↦ ?_⟩
    apply ((m i).monotone (show X j \ (X j \ A) ⊆ A by grind)).trans
    by_cases ij : i = j
    · subst i; exact (m _).monotone aj
    have pair := pair_size x c sz ij
    have up := (v i).trans (miss i o)
    by_cases ib : i = b
    · subst i
      rw [zb] at up
      have inside : X b ⊆ V := fun g r ↦ by_contradiction fun out ↦ ij (x r (all out))
      exact False.elim ((m b ⟨inside,fun f ↦ by have := ncard_le_ncard f; omega⟩).not_ge up)
    exact safe i ib _ p _ (by omega) up
  exact ⟨Y,y,po,liveY,test.fair y.1 liveY,test⟩

theorem any_groups (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d)
    (budget : (2 * Nat.card I - 3) * d + 2 * (Nat.card I - 2) ≤ 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y ∧ universal k u Y := by
  have eq : (2 * Nat.card I - 3) * d = 2 * ((Nat.card I - 2) * d) + d := by
    rw [show 2 * Nat.card I - 3 = 2 * (Nat.card I - 2) + 1 by omega,add_mul,one_mul,mul_assoc]
  apply rescue m n (by omega : 0 < d + 1) (by omega)
  rw [Nat.mul_add,Nat.mul_one]
  omega

def attainable (I G : Type*) (k : ℕ) :=
  ∀ u : I → Set G → ℕ, (∀ i, StrictMono (u i)) →
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y ∧ universal k u Y

theorem necessary (n : 3 ≤ Nat.card I) (size : Nat.card G = Nat.card I + k + d)
    (h : attainable I G k) : (Nat.card I - 2) * (d + 1) ≤ k := by
  have p := (worst_iff (k := k) n (q := k + d) (by omega : Nat.card G = _)).mp
  rw [show k + d + 1 - k = d + 1 by omega] at p
  apply p
  intro u m
  obtain ⟨Y,y,e,l,_,w⟩ := h u m
  refine ⟨Y,y,e,l,fun i X a ↦ ?_⟩
  obtain ⟨x,c,j,b⟩ := a
  obtain ⟨i',r,g⟩ := w X x c j {i} b
  rwa [mem_singleton_iff.mp r] at g

theorem edge_iff (n : 3 ≤ Nat.card I) (size : Nat.card G = Nat.card I + k) :
    attainable I G k ↔ Nat.card I ≤ k + 2 := by
  constructor
  · intro a
    have b := necessary n (d := 0) (by omega : Nat.card G = Nat.card I + k + 0) a
    rw [Nat.mul_one] at b
    omega
  intro bound u m
  apply any_groups m n (d := 0) (by omega)
  rw [Nat.mul_zero]
  omega

end FairMany.Atlas.Joint
