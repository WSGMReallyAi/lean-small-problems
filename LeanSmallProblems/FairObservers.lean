module

public import LeanSmallProblems.FairRestriction

/-! Requiring the same deletion for up to b observers interpolates
between ordinary and uniform EFk. Restriction preserves b. -/
@[expose] public section
namespace FairMany
open Set Function

def Observers (b k : ℕ) {I G : Type*} : Rule I G :=
  fun X C ↦ ∀ j (S : Set I), S.ncard ≤ b →
    ∃ D ⊆ X j, D.ncard ≤ k ∧ ∀ i ∈ S, X j \ D ∈ C i

abbrev Grouped (b : ℕ) (I G : Type*) (k : ℕ) := Passes (Observers (I := I) (G := G) b k)

variable {I J G H R T : Type*} {b k : ℕ} [LinearOrder R] [LinearOrder T]
  {X : I → Set G} {u : I → Set G → R} {v : J → Set H → T}

lemma Observers.ef (pos : 0 < b) (h : Observers b k X (contours u X)) : EF k u X := by
  intro i j
  obtain ⟨D,d,c,w⟩ := h j {i} (by rw [ncard_singleton]; omega)
  exact ⟨D,d,c,w i rfl⟩

lemma EF.observers [Finite I] (h : EF k u X) : Observers 1 k X (contours u X) := by
  intro j S size
  rcases S.eq_empty_or_nonempty with e|⟨i,m⟩
  · exact ⟨∅,empty_subset _,by simp,by simp [e]⟩
  have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr m) (by simpa using size)
  obtain ⟨D,d,c,w⟩ := h i j
  refine ⟨D,d,c,?_⟩
  rw [← eq]
  exact fun _ e ↦ by rw [mem_singleton_iff.mp e]; exact w

lemma all_observers [Finite I] (size : Nat.card I ≤ b) :
    Grouped b I G k ↔ Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k) := by
  have e : Observers (I := I) (G := G) b k = Common (fun _ D ↦ D.ncard ≤ k) := by
    funext X C
    apply propext
    constructor
    · intro h j
      obtain ⟨D,d,c,w⟩ := h j univ (by simpa using size)
      exact ⟨D,d,c,fun i ↦ w i (mem_univ _)⟩
    intro h j S _
    obtain ⟨D,d,c,w⟩ := h j
    exact ⟨D,d,c,fun i _ ↦ w i⟩
  unfold Grouped
  rw [e]

theorem Restriction.grouped [Finite H] {f : I → J} {g : G → H} {Y : J → Set H}
    (h : Restriction u v f g Y) (hf : Injective f) (hg : Injective g)
    (p : Partitioned Y) (po : Efficient v Y) (fair : Observers b k Y (contours v Y)) :
    Solves (Observers b k) u := by
  refine ⟨_,h.partition hf p,h.efficient hf hg p.1 po,fun j S c ↦ ?_⟩
  obtain ⟨D,s,t,w⟩ := fair (f j) (f '' S) (by rwa [ncard_image_of_injective _ hf])
  refine ⟨g ⁻¹' D,preimage_mono s,(preimage_size hg D).trans t,fun i m ↦ ?_⟩
  exact le_of_not_gt fun z ↦ (h.strict i (Y (f j) \ D) z).not_ge (w (f i) ⟨i,m,rfl⟩)

end FairMany
