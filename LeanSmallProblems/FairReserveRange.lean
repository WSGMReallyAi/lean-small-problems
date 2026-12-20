module

public import LeanSmallProblems.FairReserveSizes

/-! Joint realizability for any finite number of pairs. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {I G : Type*} {D : I → Pair G} {K w : I → Bool → ℕ} {c : I → ℕ}

structure Layout (D : I → Pair G) (K w : I → Bool → ℕ) (c : I → ℕ) extends Family D where
  rule : ∀ j i E, (D j).allow i E ↔ E.ncard ≤ K j i
  sizes : ∀ j i, ((D j).W i).ncard = w j i
  middle : ∀ j, (D j).center.ncard = c j

def Fits [Fintype I] (K w : I → Bool → ℕ) (c : I → ℕ) (m : ℕ) :=
  (∀ j i, K j i < w j i) ∧ (∀ j, K j true + K j false < c j) ∧
    (∑ j, cost (w j) (c j)) < m

variable [Finite G] [Fintype I]

theorem Layout.fits [Nonempty I] (d : Layout D K w c) : Fits K w c (Nat.card G) := by
  obtain ⟨a⟩ := ‹Nonempty I›
  have s (j) := (Pair.safe_iff (d.rule j)).mp (d.safe j)
  let M j := (D j).M
  have f : Feasible M := fun i j _ h u ↦
    by_contra fun e ↦ disjoint_left.mp (d.apart e) h u
  have size (j) : cost (w j) (c j) = (M j).ncard := by
    rw [cost,← d.middle,← d.sizes,← d.sizes]
    exact (D j).center_size
  refine ⟨fun j i ↦ by rw [← d.sizes]; exact (s j).1 i,
    fun j ↦ by rw [← d.middle]; exact (s j).2,?_⟩
  simp_rw [size]
  rw [f.sum_sizes,← ncard_univ]
  refine ncard_lt_ncard ⟨subset_univ _,fun sub ↦ ?_⟩
  obtain ⟨j,h⟩ := mem_iUnion.mp (sub (mem_univ (D a).z))
  rw [d.common a j] at h
  exact (D j).outside h

theorem Fits.realize (p : Fits K w c (Nat.card G)) :
    ∃ D : I → Pair G, Layout D K w c := by
  classical
  have e : Feasible (fun _ : I ↦ (∅ : Set G)) := fun _ _ _ h ↦ False.elim (notMem_empty _ h)
  obtain ⟨M,f,_,n⟩ := e.fill_sizes (fun j ↦ cost (w j) (c j)) (by simp) p.2.2.le
  have lt : (⋃ j, M j).ncard < (univ : Set G).ncard := by
    rw [← f.sum_sizes,ncard_univ]
    simp_rw [n]
    exact p.2.2
  obtain ⟨z,_,out⟩ := not_subset.mp (fun h ↦ lt.not_ge (ncard_le_ncard h))
  choose D a b r t u using fun j ↦ pieces
    (show z ∉ M j from fun h ↦ out (mem_iUnion.mpr ⟨j,h⟩)) (K j) (w j) (c j) (n j)
  refine ⟨D,⟨⟨fun i j ↦ (b i).trans (b j).symm,?_,?_⟩,r,t,u⟩⟩
  · intro i j ne
    rw [a,a]
    exact disjoint_left.mpr fun _ x y ↦ ne (f x y)
  intro j
  apply (Pair.safe_iff (r j)).mpr
  simp_rw [t,u]
  exact ⟨p.1 j,p.2.1 j⟩

theorem layout_iff [Nonempty I] :
    (∃ D : I → Pair G, Layout D K w c) ↔ Fits K w c (Nat.card G) :=
  ⟨fun ⟨_,d⟩ ↦ d.fits, Fits.realize⟩

def minimum (K : I → Bool → ℕ) := ∑ j, (2 * (K j true + K j false) + 3)

theorem minimum_iff [Nonempty I] :
    (∃ D : I → Pair G, ∃ w c, Layout D K w c) ↔ minimum K < Nat.card G := by
  constructor
  · rintro ⟨D,w,c,d⟩
    have p := d.fits
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) p.2.2
    intro j _
    unfold cost
    have := p.1 j true
    have := p.1 j false
    have := p.2.1 j
    omega
  intro h
  let u (j : I) (i) := K j i + 1
  let v (j : I) := K j true + K j false + 1
  have ok : Fits K u v (Nat.card G) := by
    refine ⟨fun _ _ ↦ Nat.lt_succ_self _,fun _ ↦ Nat.lt_succ_self _,?_⟩
    have eq (j) : cost (u j) (v j) = 2 * (K j true + K j false) + 3 := by
      unfold cost u v; omega
    simp_rw [eq]
    exact h
  obtain ⟨D,d⟩ := ok.realize
  exact ⟨D,u,v,d⟩

end FairMany.Reserve
