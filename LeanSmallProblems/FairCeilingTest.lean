module

public import LeanSmallProblems.FairCeilingBase

/-! A test in terms of the valuations alone. If no solution exists, a
single partial allocation with slack attains every person's value of
their worst (k+1)-set. The stronger local test also gives one witness
allocation for each coordinate, all over the same floor profile. -/

@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X : I → Set G} {i : I} {k : ℕ}

/-- Test a single bundle, without any feasibility hypothesis. -/
def Pays (v : Set G → R) (k : ℕ) (B : Set G) :=
  ∃ A : Set G, A.ncard = k + 1 ∧ v A ≤ v B

def Solution (u : I → Set G → R) (k : ℕ) :=
  ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X

structure Binding (u : I → Set G → R) (k : ℕ) (F : I → Set G) : Prop
    extends Top u (fun _ ↦ k + 1) F where
  slack : ∃ X, Feasible X ∧ Meets u F X ∧ (Free X).Nonempty
  active : ∀ i, Binds u (fun _ ↦ k + 1) F i

lemma Binding.pay (b : Binding u k F) (m : Meets u F X) (i : I) :
    Pays (u i) k (X i) := by
  obtain ⟨A,s,_,e⟩ := b.active i
  exact ⟨A,s,e.le.trans (m i)⟩

variable [Finite G] [Finite I] [Nonempty I]

theorem Base.obstruction (b : Base u (fun _ ↦ k + 1) F)
    (hu : ∀ i, StrictMono (u i)) (p : 0 < k) (n : ¬ Solution u k) :
    ∃ H, Binding u k H ∧ Meets u F H := by
  obtain ⟨H,t,g⟩ := extend_base b
  rcases t.dichotomy hu with h | ⟨s,w⟩
  · obtain ⟨X,x,r,_,e,_⟩ := h.fair hu p t.cap
    exact False.elim (n ⟨X,x,r,e⟩)
  exact ⟨H,⟨t,s,w⟩,g⟩

theorem obstruction (hu : ∀ i, StrictMono (u i)) (p : 0 < k) (n : ¬ Solution u k) :
    ∃ F, Binding u k F := by
  have m : Nat.card I ≤ Nat.card G := by
    by_contra! a
    obtain ⟨X,x,f,r,e⟩ := few_goods hu p (by omega)
    exact n ⟨X,⟨x,f⟩,r,e⟩
  obtain ⟨F,b⟩ := base hu (fun _ ↦ Nat.succ_pos k) m
  obtain ⟨H,w,_⟩ := b.obstruction hu p n
  exact ⟨H,w⟩

/-- Any payment of the personal benchmarks must use all goods.
Also covers the case that the benchmarks cannot all be paid. -/
theorem test (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (hard : ∀ X, Feasible X → (∀ i, Pays (u i) k (X i)) → Partitioned X) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  by_contra n
  obtain ⟨F,b⟩ := obstruction hu p n
  obtain ⟨W,w,m,z,e⟩ := b.slack
  obtain ⟨i,r⟩ := (hard W w (b.pay m)).2 z
  exact e i r

/-- Arbitrary lower bounds on benchmark costs, measured by any
superadditive cost. Only the cost of a proper subset matters. -/
theorem cost_test (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (w : Set G → ℕ) (sup : Super w) (a : I → ℕ) (S : Finset I)
    (price : ∀ i ∈ S, ∀ B, Pays (u i) k B → a i ≤ w B)
    (stock : ∀ z : G, w ({z}ᶜ) < ∑ i ∈ S, a i) : Solution u k := by
  classical
  apply test hu p
  intro X f m
  refine ⟨f,?_⟩
  intro z
  by_contra! g
  let b i := if i ∈ S then a i else 0
  have d (i) : b i ≤ w (X i) := by
    by_cases e : i ∈ S
    · simpa [b,e] using price i e _ (m i)
    simp [b,e]
  have c := charge sup f d S ({z}ᶜ) (by
    intro i _ x v h
    exact g i (mem_singleton_iff.mp h ▸ v))
  exact (stock z).not_ge (by simpa [b] using c)

/-- An inclusive boundary. Costs can be zero off the selected set. -/
theorem size_test (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (a : I → ℕ) (S : Finset I)
    (price : ∀ i ∈ S, ∀ B, B.ncard < a i → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A)
    (stock : Nat.card G ≤ ∑ i ∈ S, a i) : Solution u k := by
  apply cost_test hu p Set.ncard (fun _ _ d ↦ (ncard_union_eq d).ge) a S
  · rintro i e B ⟨A,s,d⟩
    exact le_of_not_gt fun b ↦ d.not_gt (price i e B b A s)
  intro z
  have d := ncard_lt_ncard (show ({z}ᶜ : Set G) ⊂ univ from
    ⟨subset_univ _,fun s ↦ s (mem_univ z) rfl⟩)
  rw [ncard_univ] at d
  exact d.trans_le stock

/-- Every tested person can have a different lower bound. Outside
the test group one good is charged automatically. -/
theorem selected (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (S : Finset I) (r : I → ℕ)
    (price : ∀ i ∈ S, ∀ B, B.ncard ≤ r i → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A)
    (stock : Nat.card G ≤ Nat.card I + ∑ i ∈ S, r i) : Solution u k := by
  classical
  let := Fintype.ofFinite I
  let a i := 1 + if i ∈ S then r i else 0
  apply size_test hu p a Finset.univ
  · intro i _ B b A s
    by_cases e : i ∈ S
    · simp only [a,ite_eq_left e] at b
      exact price i e B (by omega) A s
    simp only [a,ite_eq_right e] at b
    rw [(ncard_eq_zero (s := B) (by toFinite_tac)).mp (by omega)]
    exact hu i (empty_ssubset.mpr ((ncard_pos (by toFinite_tac)).mp (by omega)))
  have z : ∑ i, (if i ∈ S then r i else 0) = ∑ i ∈ S, r i := by
    rw [← Finset.sum_filter]; simp
  simpa [a,Finset.sum_add_distrib,z,Nat.card_eq_fintype_card] using stock

def Gap (v : Set G → R) (k : ℕ) :=
  ∀ B, B.ncard ≤ k → ∀ A : Set G, A.ncard = k + 1 → v B < v A

theorem two (hu : ∀ i, StrictMono (u i)) (p : 0 < k) {i j : I} (e : i ≠ j)
    (x : Gap (u i) k) (y : Gap (u j) k)
    (stock : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  apply selected hu p {i,j} (fun _ ↦ k)
  · intro l d
    simp only [Finset.mem_insert, Finset.mem_singleton] at d
    rcases d with rfl | rfl
    · exact x
    · exact y
  simpa [e,two_mul] using stock

end FairMany.Ceiling
