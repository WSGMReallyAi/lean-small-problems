module

public import LeanSmallProblems.FairLabelVector

/-! Every integer in the surplus interval is attained on the same ground sets. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} [Fintype G] {C : Set G} {g h : ℕ}

lemma Possible.interval {c : G → ℕ} (p : Possible C g c) :
    g - 2 * C.ncard ≤ ∑ x, (c x - 2) ∧ ∑ x, (c x - 2) ≤ g - 2 := by
  classical
  let a (x) := if x ∈ C then 2 else (0 : ℕ)
  have cost : ∑ x, a x = 2 * C.ncard := by
    simp only [a,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    rw [← ncard_coe_finset,mul_comm]
    simp
  constructor
  · have t : ∑ x, c x ≤ ∑ x, ((c x - 2) + a x) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases m : x ∈ C
      · simp [a,m]; omega
      simp [a,m,p.1 x m]
    rw [p.2,Finset.sum_add_distrib,cost] at t
    omega
  by_cases t : ∃ x, 2 ≤ c x
  · obtain ⟨z,m⟩ := t
    have le : ∑ x, ((c x - 2) + if x = z then 2 else 0) ≤ ∑ x, c x := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with e
      · subst x; omega
      omega
    rw [p.2,Finset.sum_add_distrib] at le
    simp at le
    omega
  push Not at t
  simp [fun x ↦ Nat.sub_eq_zero_of_le (t x).le]

theorem possible_image (ne : C.Nonempty) :
    (∃ c : G → ℕ, Possible C g c ∧ ∑ x, (c x - 2) = h) ↔
      g - 2 * C.ncard ≤ h ∧ h ≤ g - 2 := by
  classical
  refine ⟨fun ⟨c,p,e⟩ ↦ e ▸ p.interval,?_⟩
  rintro ⟨lo,hi⟩
  obtain ⟨z,m⟩ := ne
  let v := min g (h+2)
  obtain ⟨T,_,sz⟩ := exists_subset_card_eq (s := (univ : Set (Fin g))) (n := g-v)
    (by simp)
  have cap : T.ncard ≤ (C \ {z}).ncard * 2 := by
    rw [sz,ncard_sdiff_singleton_of_mem m]; unfold v; omega
  obtain ⟨F,p,t,f,b,out,_⟩ := seats cap
  have e : (⋃ x, F x) = T := Subset.antisymm (iUnion_subset t)
    (fun _ a ↦ mem_iUnion.mpr (f _ a))
  let c x := (F x).ncard + if x = z then v else 0
  refine ⟨c,⟨?_,?_⟩,?_⟩
  · intro x n
    have d : x ≠ z := fun a ↦ n (a.symm ▸ m)
    simp [c,d,out x (fun a ↦ n a.1)]
  · unfold c
    rw [Finset.sum_add_distrib,p.sum_sizes,e,sz]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold v; omega
  rw [Finset.sum_eq_single z]
  · have em : F z = ∅ := out z (by simp)
    simp only [c,em,ncard_empty,ite_true,zero_add]
    unfold v; omega
  · intro x _ n
    simpa [c,n] using Nat.sub_eq_zero_of_le (b x)
  simp

end FairMany.PairBlock

namespace FairMany.PairBlock
open Set

variable {G I : Type*} {C : Set G} [Finite G] [Finite I] [Nonempty I]
  {k b l : ℕ} {D : I → PairBlock G k}

/-- The precise threshold for a guarantee uniform in every personal approval list. -/
theorem Supply.all_lists (s : Supply D C) (hk : 0 < k) (hb : 0 < b) (pos : 0 < l) :
    (∀ E, (∀ i, E i ⊆ C) → Solves D E b l) ↔
      k < l ∨ (4 * k + 1) * C.ncard ≤ 2 * k * Nat.card I := by
  let := Fintype.ofFinite G
  constructor
  · intro all
    obtain ⟨a⟩ := ‹Nonempty I›
    have ne : C.Nonempty := ⟨_,s.mark a⟩
    have n := (ncard_pos (toFinite _)).mpr ne
    obtain ⟨c,p,e⟩ := (possible_image (g := Nat.card I) (h := Nat.card I - 2*C.ncard) ne).mpr
      ⟨le_rfl,by omega⟩
    obtain ⟨f,m,rfl⟩ := (counts_iff (I := I)).mpr p
    have t := (s.same_iff hk hb pos m).mp
      (all (sameList f) (fun i ↦ singleton_subset_iff.mpr (m i.1)))
    rw [e] at t
    refine t.imp_right fun v ↦ ?_
    by_cases sm : Nat.card I ≤ 2*C.ncard
    · rw [Nat.sub_eq_zero_of_le sm,mul_zero] at v
      omega
    have eq : Nat.card I = Nat.card I - 2*C.ncard + 2*C.ncard := by omega
    rw [eq]; nlinarith
  rintro (hi|le) E m
  · exact (s.personal_iff hk m hb pos).mpr (.inl hi)
  exact s.personal_guarantee hk m hb pos le

end FairMany.PairBlock
