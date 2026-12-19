module

public import LeanSmallProblems.FairTrace

/-! A failing bundle leaving two goods needs a shortage of free goods.
At a tight extension this follows from a forced mixed pair. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j : I} {k r : ℕ}

namespace Scene
variable (h : Scene u Z Y j)
include h

omit [Finite G] in
lemma big_count : (Big Y).ncard ≤ (Big Z).ncard := by
  have c : (Big Z)ᶜ.ncard ≤ (Big Y)ᶜ.ncard := by
    apply slots (Y := Y) h.good
    intro i a
    obtain ⟨l,t⟩ := h.sat i a
    exact ⟨l,by change ¬ (Y l).ncard ≠ 1; rwa [t],t⟩
  have := ncard_add_ncard_compl (Big Z)
  have := ncard_add_ncard_compl (Big Y)
  omega

/-- Each other pair uses at least one previously allocated good. Moreover
one pair uses two, taken from different old blocks. -/
theorem cross_pair (hu : ∀ i, StrictMono (u i)) (opt : LocalBest u Z r) (hr : 2 ≤ r)
    (ac : Accessible u Z) (up : ∀ i ∈ Big Z, u i (Z i) < u i (Y i))
    (bad : Fails u Y k (Y j)) (sz : (Y j).ncard = k + 2) :
    (∀ i ∈ Big Y, i ≠ j → ¬ Y i ⊆ Free Z) ∧
      ∃ l ∈ Big Y, l ≠ j ∧ Disjoint (Y l) (Free Z) ∧
        ∃ t ∈ Big Z, (Z t ∩ Y l).Nonempty ∧ ¬ Y l ⊆ Z t := by
  have pc (l) (b : l ∈ Big Y) (a : l ≠ j) : Piece u Z (Y l) ∧ (Y l).ncard ≤ r :=
    ⟨pair_piece hu (h.pairs _ b a) (fun x v ↦ h.low x (h.plain _ b x v)),
      (h.pairs _ b a).le.trans hr⟩
  refine ⟨fun l b a ↦ no_loose hu h.good opt h.sat h.val up b (pc l b a).1 (pc l b a).2,?_⟩
  obtain ⟨t,bt,small,mix⟩ := mixed_source hu h.good opt h.part.1 h.sat ac h.val up bad sz pc
  obtain ⟨x,z,n⟩ := not_subset.mp (show ¬ Z t ⊆ Y j by
    intro e
    rw [inter_eq_self_of_subset_right e] at small
    have := (ncard_pos (by toFinite_tac)).mpr (h.good.ne t)
    change (Z t).ncard ≠ 1 at bt
    omega)
  obtain ⟨l,y⟩ := h.part.2 x
  have lj : l ≠ j := fun e ↦ n (e ▸ y)
  have bl : l ∈ Big Y := by
    intro a
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr y)
      (by rw [ncard_singleton]; exact (show (Y l).ncard = 1 from a).le)
    exact (h.good.low _ bt x z l).not_ge (by rw [eq]; exact h.val l)
  have meet : (Z t ∩ Y l).Nonempty := ⟨x,z,y⟩
  have m := mix l bl lj meet
  obtain ⟨w,v,e⟩ := not_subset.mp m
  have ne : x ≠ w := fun a ↦ e (.inl (a ▸ z))
  have eq := eq_of_subset_of_ncard_le (show {x,w} ⊆ Y l from
    insert_subset y (singleton_subset_iff.mpr v)) (by rw [h.pairs _ bl lj,ncard_pair ne])
  refine ⟨l,bl,lj,?_,t,bt,meet,fun a ↦ m (a.trans subset_union_left)⟩
  rw [← eq,disjoint_left]
  rintro _ (rfl|a) b
  · exact b t z
  exact e (.inr ((show _ = w from a) ▸ b))

theorem free_gap (hu : ∀ i, StrictMono (u i)) (opt : LocalBest u Z r) (hr : 2 ≤ r)
    (ac : Accessible u Z) (up : ∀ i ∈ Big Z, u i (Z i) < u i (Y i))
    (bad : Fails u Y k (Y j)) (sz : (Y j).ncard = k + 2) :
    (Free Z).ncard < (Big Z).ncard := by
  obtain ⟨used,l,bl,lj,apart,_⟩ := h.cross_pair hu opt hr ac up bad sz
  have bj : j ∈ Big Y := by change (Y j).ncard ≠ 1; omega
  have small : (Y j ∩ Free Z).ncard ≤ 1 := by
    by_contra! large
    obtain ⟨A,a,_,c⟩ := exists_subset_ncard_eq (show 2 ≤ (Y j ∩ Free Z).ncard by omega)
    have gain := threat h.val bad sz (a.trans inter_subset_left) c.ge
    unfold Safe at gain
    push Not at gain
    obtain ⟨i,g⟩ := gain
    have pc := pair_piece (u := u) (Z := Z) hu c
      (fun x e ↦ h.low x (h.plain j bj x (a e).1))
    obtain ⟨W,hw,v,eq,rest⟩ := replace h.good i A (a.trans inter_subset_right) pc.1
      (fun e ↦ (pc.2 e).1) g.le (fun e ↦ (pc.2 e).2)
    apply g.not_ge
    rw [← eq]
    refine opt W hw ?_ v i
    intro b
    by_cases e : b = i
    · left; rw [e,eq,c]; exact hr
    exact .inr ⟨b,rest b e⟩
  let S := Big Y \ {l}
  let W i := Y i ∩ Free Z
  have cover : Free Z ⊆ Items W S := by
    intro x a
    obtain ⟨i,v⟩ := h.part.2 x
    have b : i ∈ Big Y := by
      intro z
      obtain ⟨t,_,eq⟩ := single_origin h.low (h.val i) (not_not.mpr z)
      exact a t (eq ▸ v)
    exact ⟨i,⟨b,fun e ↦ disjoint_left.mp apart ((show i = l from e) ▸ v) a⟩,v,a⟩
  have bound : (Free Z).ncard ≤ S.ncard * 1 := by
    apply (ncard_le_ncard cover).trans
    apply count
    intro i e
    by_cases ij : i = j
    · subst i; exact small
    have lt := ncard_lt_ncard (show W i ⊂ Y i from
      ⟨inter_subset_left,fun s ↦ used i e.1 ij (s.trans inter_subset_right)⟩)
    rw [h.pairs _ e.1 ij] at lt
    omega
  unfold S at bound
  rw [ncard_sdiff_singleton_of_mem bl,mul_one] at bound
  have := h.big_count
  have := (ncard_pos (by toFinite_tac)).mpr (show (Big Y).Nonempty from ⟨l,bl⟩)
  omega

end Scene
end FairMany.Growing
