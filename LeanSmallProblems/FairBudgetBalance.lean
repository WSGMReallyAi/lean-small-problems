module

public import LeanSmallProblems.FairBudgetVector

/-! Trading deletion budgets between targets. A potential absorbs
directed repair costs, uniformly over all finite supplies. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {K d b : I → ℕ} {E : I → Set G} {H : Set G}

/-- Directed tests allow the exception set and repair terms to depend
on whose residual is being claimed. -/
def RateMatrix (u : I → Set G → R) (E : I → Set G) (c b : I → I → ℕ) :=
  ∀ i q, i ≠ q → ∀ x ∉ E i, ¬ Blocked u q x (c i q) (b i q)

lemma pair_potential :
    (∀ i j, i ≠ j → max (b i) 1 + max (b j) 1 ≤ K i + K j) ↔
    ∃ d : I → ℕ, ∀ i q, i ≠ q → d i + max (b q) 1 ≤ K q + d q := by
  constructor
  · intro pairs
    refine ⟨fun i ↦ max (b i) 1 - K i,?_⟩
    intro i q ne
    have := pairs i q ne
    dsimp
    omega
  rintro ⟨d,cost⟩ i j ne
  have := cost i j ne
  have := cost j i ne.symm
  omega

variable [Finite G]

lemma RateMatrix.across {c r : I → I → ℕ} (test : RateMatrix u E c r)
    (pos : ∀ i q, i ≠ q → 0 < c i q)
    (cap : ∀ i q, i ≠ q → 0 < d i → c i q * d i + max (r i q) 1 ≤ K q + d q) :
    Across u K d E := by
  intro i q ne A off lo hi Y part _ big
  have hc := pos i q ne
  have bound := cap i q ne (lo.trans_le hi)
  have compare := Nat.mul_le_mul_left (c i q - 1) hi
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at compare
  have := Nat.le_mul_of_pos_left (d i) hc
  have room : c i q * A.ncard + max (r i q) 1 ≤ (Y q).ncard := by omega
  rcases install_or_block (u := u) part.1 hc room with ⟨W,⟨f,s,v⟩,g⟩|⟨x,a,z⟩
  · exact ⟨W,⟨f,by omega,v⟩,g⟩
  exact False.elim (test i q ne x (disjoint_left.mp off a.1) (z.down (le_max_left _ _)))

variable [Finite I] [Nonempty I]

/-- Add the entire number of goods to every depth. The directed
inequalities are unchanged, so no failed row can be large enough. -/
theorem balanced_rates (hu : ∀ i, StrictMono (u i))
    (size : ∀ i, (E i).ncard ≤ K i) {r : I → I → ℕ}
    (test : RateMatrix u E (fun _ _ ↦ 1) r)
    (offset : ∀ i q, i ≠ q → d i + max (r i q) 1 ≤ K q + d q) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y := by
  by_contra no
  obtain ⟨F,M,h⟩ := joint_rows hu no
  obtain ⟨i⟩ := ‹Nonempty I›
  have step : Across u K (fun i ↦ d i + Nat.card G) E := by
    apply test.across (by simp)
    intro l q ne _
    have := offset l q ne
    simp only [one_mul]; omega
  have deep := h.vector_depth hu size step i
  have := ncard_le_card (M i i)
  omega

theorem pair_budgets (hu : ∀ i, StrictMono (u i))
    (size : ∀ i, H.ncard ≤ K i) (test : ∀ i x, x ∉ H → ¬ Blocked u i x 1 (b i))
    (pairs : ∀ i j, i ≠ j → max (b i) 1 + max (b j) 1 ≤ K i + K j) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y := by
  obtain ⟨d,h⟩ := pair_potential.mp pairs
  exact balanced_rates (E := fun _ ↦ H) (r := fun _ q ↦ b q) hu size
    (fun _ q _ ↦ test q) h

theorem two_smallest (hu : ∀ i, StrictMono (u i)) (size : ∀ i, H.ncard ≤ K i)
    {r : ℕ} (hr : 1 ≤ r) (test : Substitutes u H 1 r)
    (pairs : ∀ i j, i ≠ j → 2 * r ≤ K i + K j) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y :=
  pair_budgets (b := fun _ ↦ r) hu size (fun _ _ a z ↦ a (z.mem test))
    (fun i j e ↦ by have := pairs i j e; omega)

omit [Finite G] [Nonempty I] in
/-- Project the numerical region onto any selected group. One fixed
choice outside the group works over the whole independent box. -/
theorem pair_projection (S : Set I) (L b : I → ℕ) (e : ℕ) :
    ((∀ i ∈ S, e ≤ L i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → max (b i) 1 + max (b j) 1 ≤ L i + L j) ↔
    ∃ B : ℕ, ∀ K : I → ℕ, (∀ i ∈ S, L i ≤ K i) → (∀ i ∉ S, B ≤ K i) →
      (∀ i, e ≤ K i) ∧ ∀ i j, i ≠ j → max (b i) 1 + max (b j) 1 ≤ K i + K j := by
  classical
  constructor
  · rintro ⟨size,pairs⟩
    let := Fintype.ofFinite I
    let a := Finset.univ.sup fun i ↦ max (b i) 1
    have bound (i) : max (b i) 1 ≤ a := Finset.le_sup
      (f := fun i ↦ max (b i) 1) (Finset.mem_univ i)
    refine ⟨e + 2 * a,?_⟩
    intro K inside outside
    constructor
    · intro i
      by_cases t : i ∈ S
      · exact (size i t).trans (inside i t)
      have := outside i t; omega
    intro i j ne
    have := bound i
    have := bound j
    by_cases t : i ∈ S
    · by_cases s : j ∈ S
      · exact (pairs i t j s ne).trans (Nat.add_le_add (inside i t) (inside j s))
      have := outside j s; omega
    have := outside i t; omega
  rintro ⟨B,all⟩
  let K i := if i ∈ S then L i else B
  obtain ⟨size,pairs⟩ := all K (by intro i h; simp [K,h]) (by intro i h; simp [K,h])
  exact ⟨fun i a ↦ by simpa [K,a] using size i,
    fun i a j t ne ↦ by simpa [K,a,t] using pairs i j ne⟩

omit [Finite I] [Finite G] [Nonempty I] in
/-- The same allocation and the same deletions work simultaneously
for all coordinatewise larger budgets. -/
theorem Growing.BudgetEF.mono {Y : I → Set G} (h : BudgetEF K u Y)
    {L : I → ℕ} (le : K ≤ L) : BudgetEF L u Y := by
  intro i
  obtain ⟨D,s,a,g⟩ := h i
  exact ⟨D,s,a.trans (le i),g⟩

/-- Even the outsider budgets can be fixed explicitly, independently
of the number of goods. z covers the largest selected shortfall. -/
theorem budget_box (hu : ∀ i, StrictMono (u i))
    (test : ∀ i x, x ∉ H → ¬ Blocked u i x 1 (b i)) (S : Set I) (L : I → ℕ)
    (size : ∀ i ∈ S, H.ncard ≤ L i)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → max (b i) 1 + max (b j) 1 ≤ L i + L j)
    (z : ℕ) (slack : ∀ i ∈ S, max (b i) 1 ≤ L i + z) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧
      ∀ K : I → ℕ, (∀ i ∈ S, L i ≤ K i) →
        (∀ i ∉ S, max H.ncard (max (b i) 1 + z) ≤ K i) → BudgetEF K u Y := by
  classical
  let K i := if i ∈ S then L i else max H.ncard (max (b i) 1 + z)
  have s (i) : H.ncard ≤ K i := by
    by_cases a : i ∈ S
    · simpa [K,a] using size i a
    simp [K,a]
  have p (i j) (ne : i ≠ j) : max (b i) 1 + max (b j) 1 ≤ K i + K j := by
    by_cases a : i ∈ S
    · by_cases t : j ∈ S
      · simpa [K,a,t] using pairs i a j t ne
      have := slack i a
      simp only [K,ite_eq_left a,ite_eq_right t]; omega
    by_cases t : j ∈ S
    · have := slack j t
      simp only [K,ite_eq_right a,ite_eq_left t]; omega
    simp only [K,ite_eq_right a,ite_eq_right t]; omega
  obtain ⟨Y,y,po,fair⟩ := pair_budgets hu s test p
  refine ⟨Y,y,po,fun J inside outside ↦ fair.mono ?_⟩
  intro i
  by_cases a : i ∈ S
  · simpa [K,a] using inside i a
  simpa [K,a] using outside i a

theorem one_intact (hu : ∀ i, StrictMono (u i)) {r : ℕ} (hr : 0 < r)
    (test : Substitutes u ∅ 1 r) (j : I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Safe u Y (Y j) ∧ UniformEF (2 * r) u Y := by
  classical
  let K i := if i = j then 0 else 2 * r
  have pairs (i l) (ne : i ≠ l) : 2 * r ≤ K i + K l := by
    by_cases a : i = j
    · have b : l ≠ j := fun e ↦ ne (a.trans e.symm)
      simp [K,a,b]
    simp only [K,ite_eq_right a]; omega
  obtain ⟨Y,p,o,v⟩ := two_smallest hu (by simp) hr test pairs
  obtain ⟨D,_,z,w⟩ := v j
  have e := ncard_eq_zero (s := D) (by toFinite_tac)
  rw [e.mp (by simpa [K] using z),sdiff_empty] at w
  exact ⟨Y,p,o,w,v.mono (show K ≤ fun _ ↦ 2 * r by
    intro i; by_cases t : i = j <;> simp [K,t])⟩

end FairMany
