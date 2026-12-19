module

public import LeanSmallProblems.FairPeel

/-! Strict Hall inequalities on the singleton goods in any obstruction. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {W : I → Set G} {k d : ℕ}

/-- Everyone who ranks at least one member of A strictly above every
good outside H. All ties at the cutoff must stay inside H. -/
def admirers (u : I → Set G → R) (H A : Set G) : Set I :=
  {i | ∃ x ∈ A, ∀ y ∉ H, u i {y} < u i {x}}

namespace Growing

lemma Accessible.strict_hall (ac : Accessible u W)
    (low : ∀ x ∉ Rigid W ∅, ∀ i, u i {x} < u i (W i))
    {A : Set G} (sub : A ⊆ Rigid W ∅) (ne : A.Nonempty) :
    A.ncard < (admirers u (Rigid W ∅) A).ncard := by
  let S := {l | ∃ x ∈ A, W l = {x}}
  have cover (x) (a : x ∈ A) : ∃ l ∈ S, W l = {x} := by
    obtain ⟨l,b,v⟩ := sub a
    have s : l ∉ Big W := fun h ↦ b (.inr h)
    have eq := (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr v)
      (by rw [ncard_singleton]; exact (not_not.mp s).le)).symm
    exact ⟨l,⟨x,a,eq⟩,eq⟩
  have le : A.ncard ≤ S.ncard := by
    choose f b eq using fun x : A ↦ cover x x.property
    have inj : Injective f := by
      intro x y g
      exact Subtype.ext (singleton_eq_singleton_iff.mp
        ((eq x).symm.trans ((congrArg W g).trans (eq y))))
    have := ncard_le_ncard (range_subset_iff.mpr b)
    rwa [ncard_range_of_injective inj,Nat.card_coe_set_eq] at this
  have more : S ⊂ admirers u (Rigid W ∅) A := by
    refine ⟨?_,?_⟩
    · rintro l ⟨x,a,e⟩
      exact ⟨x,a,fun y b ↦ by rw [← e]; exact low y b l⟩
    intro inside
    have big : Big W ⊆ Sᶜ := by
      rintro l b ⟨x,_,e⟩
      exact b (by rw [e,ncard_singleton])
    have cl : SinglesClosed u W Sᶜ := by
      rintro i h l _ v ⟨x,a,e⟩
      apply h
      exact inside ⟨x,a,fun y b ↦ (low y b i).trans_le (by rwa [← e])⟩
    obtain ⟨x,a⟩ := ne
    obtain ⟨l,b,_⟩ := cover x a
    exact ac _ big cl l b
  exact le.trans_lt (ncard_lt_ncard more)

end Growing

variable [Nonempty I]

lemma Growing.crowded_optimum (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ b W, Nat.card G = Nat.card I + k + b ∧ 0 < b ∧ b ≤ d ∧ Limited u W 2 ∧
      0 < (Big W).ncard ∧ (Big W).ncard < b ∧ Accessible u W ∧
      (∀ x ∉ Rigid W ∅, ∀ i, u i {x} < u i (W i)) ∧
      (Rigid W ∅).ncard + (Big W).ncard = Nat.card I := by
  have large : Nat.card I + k + 1 < Nat.card G := by
    by_contra! small
    obtain ⟨Y,h,a,po,z⟩ := extra_goods hk small hu
    exact no ⟨Y,⟨h,a⟩,po,z⟩
  let b := Nat.card G - (Nat.card I + k)
  have e : Nat.card G = Nat.card I + k + b := by unfold b; omega
  obtain ⟨f,_,inj,_⟩ := pool_exists u (by omega)
  have g : Good u (fun i ↦ {f i}) := by
    refine ⟨?_,by simp,by simp [Big],by simp [Big]⟩
    intro i j x a c
    exact inj ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp c))
  obtain ⟨W,w,_⟩ := limited_above g (by decide : 2 ≤ 2) (by simp)
  obtain ⟨few,ac,low⟩ := w.few_roots hu e hk (by omega) (by omega) no
  have eq : (Rigid W ∅).ncard = (Big W)ᶜ.ncard := by
    simp only [Rigid,empty_union]
    simpa using items_exact w.alloc (Big W)ᶜ 1
      (fun _ a ↦ not_not.mp (show _ ∉ Big W from a))
  obtain ⟨l⟩ := (inferInstance : Nonempty I)
  have ne : (Big W).Nonempty := by
    by_contra h
    exact (show l ∉ (∅ : Set I) by simp)
      (ac ∅ (not_nonempty_iff_eq_empty.mp h).subset (by simp [SinglesClosed]) l)
  have := (ncard_pos (by toFinite_tac)).mpr ne
  have := ncard_add_ncard_compl (Big W)
  exact ⟨b,W,e,by omega,by omega,w,by omega,few,ac,low,by omega⟩

/-- A negative instance would force a large set H satisfying a strict
Hall inequality on every nonempty subset. It survives every pruning pass. -/
theorem necessary_crowd (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ H : Set G, Nat.card I < H.ncard + d ∧ H.ncard < Nat.card I ∧
      (∀ t, H ⊆ survivors u t) ∧
      ∀ A ⊆ H, A.Nonempty → A.ncard < (admirers u H A).ncard := by
  obtain ⟨b,W,e,hb,bd,w,ne,few,ac,low,eq⟩ := crowded_optimum hu hk dk m no
  exact ⟨Rigid W ∅,by omega,by omega,ac.survive low,fun _ a c ↦ ac.strict_hall low a c⟩

theorem hall_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d)
    (cut : ∀ H ⊆ survivors u (Nat.card G), Nat.card I < H.ncard + d →
      H.ncard < Nat.card I → ∃ A ⊆ H, A.Nonempty ∧ (admirers u H A).ncard ≤ A.ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨H,b,c,s,h⟩ := necessary_crowd hu hk dk m no
  obtain ⟨A,a,v,g⟩ := cut H (s _) b c
  exact g.not_gt (h A a v)

/-- The first open arithmetic step of the n+2k line. -/
theorem ten_hall (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (cut : ∀ H ⊆ survivors u (Nat.card G), Nat.card I < H.ncard + 5 →
      H.ncard < Nat.card I → ∃ A ⊆ H, A.Nonempty ∧ (admirers u H A).ncard ≤ A.ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  hall_surplus hu (by decide) le_rfl (by omega) cut

end FairMany
