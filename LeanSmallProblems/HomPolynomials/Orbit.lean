module
public import LeanSmallProblems.HomPolynomials.Forest

/-! # Projections of signed orbit tensors and faithful finite views -/

@[expose] public section
namespace HomOrbit

open Finset

variable {E I A K : Type*} [Field K]

/-- In a nonzero marginal, if dropping i makes every fibre sum zero, any
word must have a distinct partner changing only coordinate i. -/
theorem partner (s : Finset E) (J : Finset I) (x : E → I → A)
    (c : E → K) (nz : ∀ e ∈ s, c e ≠ 0)
    (sep : ∀ e ∈ s, ∀ u ∈ s, (∀ j ∈ J, x e j = x u j) → e = u)
    (i : I) (e : E) (he : e ∈ s) (row : Finset E)
    (mem : ∀ u, u ∈ row ↔ u ∈ s ∧ ∀ j ∈ J, j ≠ i → x e j = x u j)
    (cancel : ∑ u ∈ row, c u = 0) :
    ∃ u ∈ s, x e i ≠ x u i ∧ ∀ j ∈ J, j ≠ i → x e j = x u j := by
  classical
  by_contra h
  have eq : row = {e} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨(mem e).mpr ⟨he,by simp⟩,?_⟩
    intro u hu
    obtain ⟨hs,agree⟩ := (mem u).mp hu
    apply sep u hs e he
    intro j hj
    by_cases hj' : j = i
    · subst j
      exact (not_not.mp fun ne => h ⟨u,hs,ne,agree⟩).symm
    · exact (agree j hj hj').symm
  rw [eq,sum_singleton] at cancel
  exact nz e he cancel

variable [DecidableEq A]

/-- Multiplicities on a fully retained set of slots. -/
def counts (P : Finset I) (x : E → I → A) (e : E) (a : A) : ℕ :=
  ∑ j ∈ P, if x e j = a then 1 else 0

/-- Several orbits may have the same multiplicities. All we need are
single-coordinate partners and an upper bound on the number of
multiplicity vectors, not a symmetric group action. -/
theorem retained (s : Finset E) (P : Finset I) (x : E → I → A)
    (letters : Finset A) (ne : s.Nonempty)
    (used : ∀ e ∈ s, ∀ j ∈ P, x e j ∈ letters)
    (change : ∀ e ∈ s, ∀ j ∈ P, ∃ u ∈ s, x e j ≠ x u j ∧
      ∀ k ∈ P, k ≠ j → x e k = x u k)
    [DecidableEq (A → ℕ)] : P.card + 1 ≤ (s.image (counts P x)).card := by
  classical
  apply HomForest.shadow letters _ id _ (ne.image _)
  · intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    simp only [id,counts]
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ P, (1 : ℕ) := by
        apply sum_congr rfl
        intro j hj
        exact sum_ite_eq_of_mem letters _ (fun _ => (1 : ℕ)) (used e he j hj)
      _ = _ := by simp
  · intro v hv a _ ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,eq⟩ : ∃ j ∈ P, x e j = a := by
      by_contra! h
      have z : counts P x e a = 0 := sum_eq_zero fun j hj => by simp [h j hj]
      exact ha.ne' z
    obtain ⟨u,hu,diff,rest⟩ := change e he j hj
    refine ⟨counts P x u,mem_image_of_mem _ hu,?_,?_⟩
    · simp only [id,counts]
      rw [← sum_erase_add _ _ hj, ← sum_erase_add _ (fun j => if x e j = a then 1 else 0) hj]
      have h : ∀ k ∈ P.erase j, x u k = x e k :=
        fun k hk => (rest k (mem_erase.mp hk).2 (mem_erase.mp hk).1).symm
      have neq : x u j ≠ a := Ne.symm (eq ▸ diff : a ≠ x u j)
      rw [ite_eq_right neq,ite_eq_left eq,add_zero, Nat.add_right_cancel_iff]
      exact sum_congr rfl fun k hk => by rw [h k hk]
    · intro b _ nb
      apply sum_le_sum
      intro k hk
      by_cases h : k = j
      · subst k; simp [eq,Ne.symm nb]
      · rw [rest k hk h]

/-- A colouring can report extra closed walks, but cannot drop real
closures. At the least true count even a single false report is impossible. -/
theorem faithful (s : Finset I) (actual reported : I → ℕ) (m : ℕ)
    (mono : ∀ i ∈ s, actual i ≤ reported i)
    (least : m ≤ ∑ i ∈ s, actual i) (attained : ∑ i ∈ s, reported i = m) :
    ∀ i ∈ s, actual i = reported i :=
  (sum_eq_sum_iff_of_le mono).mp (le_antisymm (sum_le_sum mono) (attained.le.trans least))

/-- Comparing endpoints of two routes reduces to checking whether one
endpoint is identified with the other by the colour map. -/
theorem endpoints {V C : Type*} [DecidableEq V] [DecidableEq C] (c : V → C) (x y : V)
    (h : (if x = y then 1 else 0 : ℕ) = if c x = c y then 1 else 0)
    : c x = c y ↔ x = y := by
  constructor
  · intro eq
    by_contra ne
    simp [eq,ne] at h
  · exact congrArg c

end HomOrbit
