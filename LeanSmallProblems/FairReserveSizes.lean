module

public import LeanSmallProblems.FairReserveMarket

/-! Exact numerical range of the private pieces for cardinality budgets. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {G : Type*} [Finite G]

lemma Pair.center_size (P : Pair G) :
    P.center.ncard + ((P.W true).ncard + (P.W false).ncard) = P.M.ncard := by
  have e : P.center = P.M \ (P.W true ∪ P.W false) := by
    ext x; simp [center,T,not_or]; tauto
  rw [e,← ncard_union_eq (show Disjoint (P.W true) (P.W false) from P.apart true)]
  exact ncard_sdiff_add_ncard_of_subset (union_subset (P.sub _) (P.sub _))

/-- The union of two permitted deletions can cover exactly the sets
of size at most the sum of the two individual budgets. -/
lemma uncovered {C : Set G} {a b : ℕ} :
    (∀ D E : Set G, D.ncard ≤ a → E.ncard ≤ b → ¬ C ⊆ D ∪ E) ↔ a+b < C.ncard := by
  constructor
  · intro h
    obtain ⟨D,d,l⟩ := exists_subset_card_eq (s := C) (min_le_right a C.ncard)
    have := ncard_sdiff_add_ncard_of_subset d
    by_contra! bad
    apply h D (C \ D) (by omega) (by omega)
    intro x hx
    by_cases t : x ∈ D
    · exact .inl t
    exact .inr ⟨hx,t⟩
  intro h D E u v sub
  exact h.not_ge ((ncard_le_ncard sub).trans ((ncard_union_le D E).trans (Nat.add_le_add u v)))

lemma Pair.safe_iff {P : Pair G} {K : Bool → ℕ}
    (rule : ∀ i D, P.allow i D ↔ D.ncard ≤ K i) :
    P.Safe ↔ (∀ i, K i < (P.W i).ncard) ∧ K true + K false < P.center.ncard := by
  constructor
  · intro s
    constructor
    · exact fun i ↦ lt_of_not_ge fun le ↦ s.wing i _ ((rule i _).mpr le) Subset.rfl
    exact uncovered.mp fun D E u v ↦ s.core true D E ((rule _ _).mpr u) ((rule _ _).mpr v)
  rintro ⟨w,c⟩
  refine ⟨fun i ↦ (rule i _).mpr (by simp),?_,?_⟩
  · exact fun i D x u ↦ (w i).not_ge ((ncard_le_ncard u).trans ((rule _ _).mp x))
  intro i D E x y
  have b : K i + K (!i) < P.center.ncard := by cases i <;> simp [add_comm] at * <;> omega
  exact uncovered.mpr b D E ((rule _ _).mp x) ((rule _ _).mp y)

lemma Pair.residue_iff {P : Pair G} {K : Bool → ℕ}
    (rule : ∀ i D, P.allow i D ↔ D.ncard ≤ K i) (i) (A : Set G) :
    P.Residue i A ↔ (P.T i).ncard ≤ (A ∩ P.T i).ncard + K (!i) := by
  have e : P.T i \ (A ∩ P.T i) = P.T i \ A := by ext; simp
  have n := ncard_sdiff_add_ncard_of_subset (inter_subset_right (s := A) (t := P.T i))
  rw [e] at n
  constructor
  · rintro ⟨D,t,u⟩
    have a : P.T i \ A ⊆ D := fun _ h ↦ by_contra fun no ↦ h.2 (u ⟨h.1,no⟩)
    have := (ncard_le_ncard a).trans ((rule _ _).mp t)
    omega
  intro h
  exact ⟨P.T i \ A,(rule _ _).mpr (by omega),fun _ t ↦ by_contra fun p ↦ t.2 ⟨t.1,p⟩⟩

def cost (w : Bool → ℕ) (c : ℕ) := c + (w true + w false)

theorem pieces {M : Set G} {z : G} (out : z ∉ M) (K w : Bool → ℕ) (c : ℕ)
    (size : M.ncard = cost w c) :
    ∃ P : Pair G, P.M = M ∧ P.z = z ∧ (∀ i D, P.allow i D ↔ D.ncard ≤ K i) ∧
      (∀ i, (P.W i).ncard = w i) ∧ P.center.ncard = c := by
  unfold cost at size
  obtain ⟨L,l,a⟩ := exists_subset_card_eq (s := M) (show w true ≤ M.ncard by omega)
  have n := ncard_sdiff_add_ncard_of_subset l
  obtain ⟨R,r,b⟩ := exists_subset_card_eq (s := M \ L) (show w false ≤ _ by omega)
  have sep : Disjoint R L := disjoint_sdiff_left.mono_left r
  let P : Pair G := {
    M := M, W := fun i ↦ if i then L else R, z := z
    allow := fun i D ↦ D.ncard ≤ K i
    outside := out
    sub := by rintro (_|_) <;> [exact r.trans sdiff_subset; exact l]
    apart := by rintro (_|_) <;> [exact sep; exact sep.symm] }
  have f (i) : (P.W i).ncard = w i := by cases i <;> [exact b; exact a]
  refine ⟨P,rfl,rfl,fun _ _ ↦ Iff.rfl,f,?_⟩
  have h := P.center_size
  rw [f,f,show P.M = M by rfl] at h
  omega

end FairMany.Reserve
