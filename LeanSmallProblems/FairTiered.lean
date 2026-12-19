module

public import LeanSmallProblems.FairDemand

/-! Application with unrestricted preferences of one agent and arbitrary
pair rankings of all agents, subject to strict inclusion and tier bounds. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k d : ℕ}

omit [Finite I] [Nonempty I] in
lemma no_ordinary_demand {v : Set G → R} {P A : Set G}
    (hv : StrictMono v) (sub : A ⊆ Pᶜ) (sz : A.ncard = 3)
    (single : ∀ x ∉ P, ∀ y ∉ P, v {x} = v {y})
    (high : ∀ x ∈ P, v A ≤ v {x})
    (three : ∀ B ⊆ Pᶜ, B.ncard = 3 → v A ≤ v B) :
    ¬ Demand v A A := by
  rintro ⟨C,ne,c,_,low,_,g,extra⟩
  have bound (B : Set G) (a : v B < v A) : B ⊆ Pᶜ :=
    fun x b p ↦ a.not_ge ((high x p).trans (hv.monotone (singleton_subset_iff.mpr b)))
  have := (ncard_pos (by toFinite_tac)).mpr ne
  by_cases e : C.ncard = 2
  · obtain ⟨x,out,gt⟩ := extra e
    exact gt.not_ge (three _ (bound _ gt) (by rw [ncard_insert_of_notMem out,e]))
  obtain ⟨x,t⟩ := ncard_eq_one.mp (show C.ncard = 1 by omega)
  obtain ⟨y,a⟩ := (ncard_pos (s := A) (by toFinite_tac)).mp (by omega)
  have z := single y (sub a) x (bound C g (by simp [t]))
  exact (low y a).ne (by rwa [t])

omit [Nonempty I] in
lemma priority_contains (hu : ∀ i, StrictMono (u i)) {P H : Set G} {q : I}
    (few : H.ncard < Nat.card G) (many : 3 ≤ (Pᶜ).ncard)
    (single : ∀ i, i ≠ q → ∀ x ∉ P, ∀ y ∉ P, u i {x} = u i {y})
    (high : ∀ i, i ≠ q → ∀ A ⊆ Pᶜ, A.ncard = 3 → ∀ x ∈ P, u i A ≤ u i {x})
    (hall : ∀ A ⊆ H, A.Nonempty → A.ncard < (admirers u H A).ncard) :
    H ⊆ P := by
  intro x a
  by_contra out
  have more := hall {x} (singleton_subset_iff.mpr a) (singleton_nonempty _)
  have size := ncard_sdiff_add_ncard_of_subset (show {x} ⊆ Pᶜ from singleton_subset_iff.mpr out)
  rw [ncard_singleton] at size
  obtain ⟨D,sd,_,two⟩ := exists_subset_ncard_eq (show 2 ≤ (Pᶜ \ {x}).ncard by omega)
  have triple : (insert x D).ncard = 3 := by
    rw [ncard_insert_of_notMem (fun a ↦ (sd a).2 (mem_singleton _)),two]
  obtain ⟨y,ny⟩ := (ncard_pos (s := Hᶜ) (by toFinite_tac)).mp
    (by have := ncard_add_ncard_compl H; omega)
  have sub : admirers u H {x} ⊆ {q} := by
    rintro i ⟨z,hz,g⟩
    rw [mem_singleton_iff] at hz
    subst z
    by_contra e
    apply (g y ny).not_ge
    by_cases py : y ∈ P
    · exact (hu i).monotone (singleton_subset_iff.mpr (mem_insert x D)) |>.trans
        (high i e _ (insert_subset out (sd.trans sdiff_subset)) triple y py)
    exact (single i e x out y py).le
  have := ncard_le_ncard sub
  rw [ncard_singleton] at more this
  omega

/-- Outside P, the nonexceptional agents tie all singletons, and they
tie all triples. A single good in P weakly beats an outside triple.
No ordering of pairs within the ordinary tier is required. -/
theorem tiered_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (P : Set G) (q : I)
    (room : P.ncard + d ≤ Nat.card I + 1)
    (single : ∀ i, i ≠ q → ∀ x ∉ P, ∀ y ∉ P, u i {x} = u i {y})
    (high : ∀ i, i ≠ q → ∀ A ⊆ Pᶜ, A.ncard = 3 → ∀ x ∈ P, u i A ≤ u i {x})
    (three : ∀ i, i ≠ q → ∀ A ⊆ Pᶜ, A.ncard = 3 →
      ∀ B ⊆ Pᶜ, B.ncard = 3 → u i A = u i B) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨b,h,m',_,_,_,H,F,_,_,dis,_,hall,challenge⟩ := necessary_demands hu hk dk m no
  have := ncard_add_ncard_compl P
  have inc := priority_contains (H := H) hu (by omega) (by omega) single high hall
  have := ncard_le_ncard inc
  have eq := eq_of_subset_of_ncard_le inc (by omega)
  obtain ⟨s,hs,c,T,t,w,z⟩ := challenge q
  obtain ⟨A,a,_,e⟩ := exists_subset_ncard_eq (show s ≤ T.ncard by omega)
  obtain ⟨i,ne,g⟩ := z A a e
  have sub : A ⊆ Pᶜ := by
    rw [← eq]
    exact fun x ax hx ↦ disjoint_left.mp dis hx (t (a ax))
  have sz : A.ncard = 3 := by omega
  exact no_ordinary_demand (hu i) sub sz (single i ne) (high i ne _ sub sz)
    (fun B v f ↦ (three i ne _ sub sz B v f).le) (g.restrict (a.trans t))

end FairMany
