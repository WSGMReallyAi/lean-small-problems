module

public import LeanSmallProblems.FairDemandSupport

/-! A topological numbering and a single set function suffice. -/
@[expose] public section
namespace FairMany.Deletion
open Set Function

variable {I : Type} [Finite I] {p : Table I} {E : I → Set I}

lemma Acyclic.number_on (e : Acyclic E) (A : Set I) :
    ∃ r : I → ℕ, InjOn r A ∧ (∀ i ∈ A, r i < A.ncard) ∧
      ∀ j ∈ A, ∀ i ∈ A, i ∈ E j → r i < r j := by
  classical
  rcases A.eq_empty_or_nonempty with h|a
  · exact ⟨fun _ ↦ 0,by simp [h],by simp [h]⟩
  obtain ⟨b,m,s⟩ := e A a
  let D := A \ {b}
  have lt : D.ncard < A.ncard := ncard_lt_ncard
    ⟨sdiff_subset,fun t ↦ (t m).2 rfl⟩
  obtain ⟨r,inj,bound,order⟩ := e.number_on D
  let t i := if i = b then D.ncard else r i
  have small {i} (w : i ∈ A) (n : i ≠ b) : t i < D.ncard := by
    simpa [t,n] using bound i ⟨w,n⟩
  have big : t b = D.ncard := by simp [t]
  refine ⟨t,?_,?_,?_⟩
  · intro i hi j hj a
    by_cases u : i = b
    · subst i
      by_contra ne
      exact (small hj (Ne.symm ne)).ne (a.symm.trans big)
    by_cases v : j = b
    · subst j; exact False.elim ((small hi u).ne (a.trans big))
    exact inj ⟨hi,u⟩ ⟨hj,v⟩ (by simpa [t,u,v] using a)
  · intro i w
    by_cases u : i = b
    · rwa [u,big]
    exact (small w u).trans lt
  intro j w i h g
  have u : i ≠ b := fun q ↦ s j w (q ▸ g)
  by_cases v : j = b
  · rw [v,big]; exact small h u
  simpa [t,u,v] using order j ⟨w,v⟩ i ⟨h,u⟩ g
termination_by A.ncard

def before (r : I → ℕ) (j : I) := {i | r i < r j}

lemma order_acyclic (r : I → ℕ) : Acyclic (before r) := by
  intro A a
  obtain ⟨j,h,t⟩ := Set.Finite.exists_maximalFor r A (toFinite _) a
  exact ⟨j,h,fun i b w ↦ (show r j < r i from w).not_ge (t b (le_of_lt w))⟩

def decode (r : I → ℕ) (q : Set I → ℕ) : Table I :=
  fun j S ↦ q (insert j (S ∩ before r j))

open Classical in
noncomputable def pack (r : I → ℕ) (p : Table I) (A : Set I) :=
  if a : A.Nonempty then
    p (Classical.choose (Set.Finite.exists_maximalFor r A (toFinite _) a)) A
  else 0

lemma pack_at {r : I → ℕ} (inj : Injective r) (p : Table I) {A : Set I} {j : I}
    (a : j ∈ A) (h : ∀ i ∈ A, r i ≤ r j) : pack r p A = p j A := by
  classical
  have ne : A.Nonempty := ⟨j,a⟩
  let u := Set.Finite.exists_maximalFor r A (toFinite _) ne
  obtain ⟨b,t⟩ := Classical.choose_spec u
  have e : Classical.choose u = j := inj (le_antisymm (h _ b) (t a (h _ b)))
  unfold pack
  rw [dite_eq_left ne,e]

theorem Valid.compress (v : Valid p) :
    ∃ r : I → ℕ, Injective r ∧ (∀ i, r i < Nat.card I) ∧ decode r (pack r p) = p := by
  obtain ⟨r,h,b,o⟩ := v.acyclic.number_on univ
  have inj : Injective r := fun _ _ a ↦ h (mem_univ _) (mem_univ _) a
  refine ⟨r,inj,fun i ↦ by simpa using b i (mem_univ _),?_⟩
  funext j S
  have sub : support p j ⊆ before r j := fun i a ↦ o j (mem_univ _) i (mem_univ _) a
  have eq : insert j (S ∩ before r j) ∩ support p j = S ∩ support p j := by
    have n := v.acyclic.self j
    ext i
    simp only [mem_inter_iff,mem_insert_iff]
    grind
  unfold decode
  rw [pack_at inj p (mem_insert j _),v.reduce j (insert _ _),eq,← v.reduce]
  rintro i (a|a)
  · rw [a]
  exact le_of_lt a.2

theorem decode_iff (r : I → ℕ) (q : Set I → ℕ) :
    Possible (decode r q) ↔ ∀ j, Row j (decode r q j) := by
  rw [possible_iff]
  refine ⟨Valid.rows,fun a ↦ ⟨a,?_⟩⟩
  intro A h
  obtain ⟨i,t,u⟩ := order_acyclic r A h
  refine ⟨i,t,fun j b ↦ ?_⟩
  have eq (l : I) (n : l ∉ before r j) : ({l} : Set I) ∩ before r j = ∅ := by
    ext x; simp; grind
  simpa only [decode,eq i (u j b),eq j ((order_acyclic r).self j)] using (a j).own

theorem packed_tests {G R : Type} [LinearOrder R] [Finite G]
    {X : I → Set G} {u : I → Set G → R} (m : ∀ i, StrictMono (u i))
    (x : Feasible X) (po : Efficient u X) :
    ∃ (r : I → ℕ) (q : Set I → ℕ), Injective r ∧ (∀ i, r i < Nat.card I) ∧
      ∀ T : Reserve.Tests I, Reserve.examine T X (contours u X) ↔
        ∀ j S l, T j S l → q (insert j (S ∩ before r j)) ≤ l := by
  obtain ⟨p,h,_⟩ := record m X
  obtain ⟨r,inj,b,eq⟩ := (h.valid m x po).compress
  refine ⟨r,pack r p,inj,b,fun T ↦ ?_⟩
  have r2 : Records (decode r (pack r p)) u X := by rw [eq]; exact h
  exact r2.tests T

open Bits in
theorem packed_bits {r : I → ℕ} (inj : Injective r) :
    Nat.card (Blocks I) = 4 * Nat.card I ^ 2 ∧ Partitioned (fixed (I := I)) ∧
      ∀ B : Set (Set I), ∃ p, support p = before r ∧ Realizes p fixed ∧
        ∀ A : Set I, 2 ≤ A.ncard → (Nat.card I + A.ncard ≤ pack r p A ↔ A ∈ B) := by
  obtain ⟨n,x,t⟩ := all_bits (order_acyclic r)
  refine ⟨n,x,fun B ↦ ?_⟩
  let C (j : I) := {S : Set I | insert j S ∈ B}
  obtain ⟨s,w,z⟩ := t C
  refine ⟨_,s,w,fun A a ↦ ?_⟩
  have ne := (ncard_pos (toFinite A)).mp (by omega)
  obtain ⟨j,h,m⟩ := Set.Finite.exists_maximalFor r A (toFinite _) ne
  have high (i) (g : i ∈ A) : r i ≤ r j := le_of_not_gt fun l ↦ l.not_ge (m g l.le)
  have sub : A \ {j} ⊆ before r j := by
    intro i b
    exact lt_of_le_of_ne (high i b.1) (fun e ↦ b.2 (inj e))
  have size := ncard_sdiff_singleton_of_mem h
  have bit := z j _ sub ((ncard_pos (toFinite _)).mp (by omega))
  have e : A \ {j} ∩ before r j = A ∩ before r j := by
    have := (order_acyclic r).self j
    ext; simp only [mem_inter_iff,mem_sdiff,mem_singleton_iff]; grind
  rw [pack_at inj _ h high]
  unfold joint at bit ⊢
  rw [e] at bit
  change _ ↔ insert j (A \ {j}) ∈ B at bit
  rw [insert_sdiff_singleton,insert_eq_of_mem h] at bit
  rw [← bit]
  omega

variable {G R : Type} [LinearOrder R] {X : I → Set G} {u : I → Set G → R} {r : I → ℕ}

omit [Finite I] in
/-- The full observer set for each target is a prefix of the numbering. -/
theorem prefix_iff {q : Set I → ℕ} (h : Records (decode r q) u X) (k : I → ℕ) :
    Common (fun j D ↦ D.ncard ≤ k j) X (contours u X) ↔
      ∀ j, q (insert j (before r j)) ≤ k j := by
  simpa only [decode,univ_inter] using h.common k

/-- A bound for groups of at most b observers reads exactly the entries
indexed by at most b+1 people, including the target. -/
theorem small_iff (inj : Injective r) (h : Records (decode r (pack r p)) u X)
    (b k : ℕ) : Observers b k X (contours u X) ↔
      ∀ A : Set I, A.ncard ≤ b + 1 → pack r p A ≤ k := by
  rw [h.observers]
  constructor
  · intro t A a
    rcases A.eq_empty_or_nonempty with z|ne
    · simp [z,pack]
    obtain ⟨j,m,f⟩ := Set.Finite.exists_maximalFor r A (toFinite _) ne
    have s : A \ {j} ⊆ before r j := by
      intro i w
      have le := le_of_not_gt (fun g : r j < r i ↦ g.not_ge (f w.1 g.le))
      exact lt_of_le_of_ne le (fun e ↦ w.2 (inj e))
    have u := t j (A \ {j}) (by rw [ncard_sdiff_singleton_of_mem m]; omega)
    rwa [decode,inter_eq_left.mpr s,insert_sdiff_singleton,insert_eq_of_mem m] at u
  intro t j S a
  exact t _ ((ncard_insert_le _ _).trans (Nat.add_le_add
    ((ncard_le_ncard inter_subset_left).trans a) le_rfl))

end FairMany.Deletion
