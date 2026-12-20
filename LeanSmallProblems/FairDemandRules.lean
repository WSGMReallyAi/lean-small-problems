module

public import LeanSmallProblems.FairDemandRealize

/-! Completeness of the rules of inference for deletion tests at a fixed outcome. -/
@[expose] public section
namespace FairMany.Deletion
open Set Reserve
variable {I G R : Type} [LinearOrder R] {p : Table I} {X : I → Set G}
  {u : I → Set G → R} {j : I} {f : Set I → ℕ} {T : Tests I}

theorem Records.ordinary (r : Records p u X) (k : ℕ) :
    EF k u X ↔ ∀ i j, p j {i} ≤ k := by
  simp only [EF,← r _ _ _,Pass,mem_singleton_iff,forall_eq]

theorem Records.common (r : Records p u X) (k : I → ℕ) :
    Common (fun j D ↦ D.ncard ≤ k j) X (contours u X) ↔ ∀ j, p j univ ≤ k j := by
  simp [Common,contours,← r _ _ _,Pass]

theorem Records.observers (r : Records p u X) (b k : ℕ) :
    Observers b k X (contours u X) ↔ ∀ j S, S.ncard ≤ b → p j S ≤ k := by
  simp only [Observers,contours,← r _ _ _,Pass,mem_ofPred_eq]

theorem Records.matrix (r : Records p u X) (B : I → I → ℕ) :
    examine (directed B) X (contours u X) ↔ ∀ i j, p j {i} ≤ B i j := by
  rw [r.tests]
  constructor
  · exact fun h i j ↦ h j _ _ ⟨i,rfl,rfl⟩
  rintro h j S l ⟨i,rfl,rfl⟩
  exact h i j

open Classical in
noncomputable def single (j : I) (f : Set I → ℕ) : Table I :=
  fun i ↦ if i = j then f else fun _ ↦ 0

lemma Row.single_valid (h : Row j f) : Valid (single j f) := by
  classical
  constructor
  · intro i
    by_cases e : i = j
    · subst i; simpa [single] using h
    simp only [single,e,↓reduceIte]
    exact ⟨rfl,monotone_const,fun _ _ ↦ le_rfl⟩
  intro A a
  by_cases b : j ∈ A
  · refine ⟨j,b,fun i _ ↦ ?_⟩
    by_cases e : i = j <;> simp [single,e,h.own]
  obtain ⟨i,w⟩ := a
  exact ⟨i,w,fun l t ↦ by simp [single,show l ≠ j from fun e ↦ b (e ▸ t)]⟩

inductive Derives (T : Tests I) (j : I) : Set I → ℕ → Prop
  | own : Derives T j {j} 0
  | given {S l} : T j S l → Derives T j S l
  | weaken {A B a b} : Derives T j A a → B ⊆ A → a ≤ b → Derives T j B b
  | combine {A B a b} : Derives T j A a → Derives T j B b → Derives T j (A ∪ B) (a + b)

theorem Derives.sound {S l} (d : Derives T j S l) (h : Row j f)
    (t : ∀ A a, T j A a → f A ≤ a) : f S ≤ l := by
  induction d with
  | own => exact h.own.le
  | given b => exact t _ _ b
  | weaken _ s b ih => exact (h.mono s).trans (ih.trans b)
  | combine _ _ ih ig => exact (h.add _ _).trans (Nat.add_le_add ih ig)

/-- Truncation above the queried budget also handles unbounded coordinates. -/
lemma separate {S l} (bad : ¬ Derives T j S l) :
    ∃ f, Row j f ∧ (∀ A a, T j A a → f A ≤ a) ∧ l < f S := by
  classical
  have ex (A : Set I) : ∃ a, Derives T j A a ∨ l < a := ⟨l + 1,.inr (by omega)⟩
  let f A := Nat.find (ex A)
  have e (A a) : f A ≤ a ↔ Derives T j A a ∨ l < a := by
    refine ⟨fun s ↦ ?_,Nat.find_min' (ex A)⟩
    rcases Nat.find_spec (ex A) with h|h
    · exact .inl (h.weaken Subset.rfl s)
    exact .inr (h.trans_le s)
  refine ⟨f,⟨Nat.eq_zero_of_le_zero ((e _ _).mpr (.inl .own)),?_,?_⟩,
    fun A a t ↦ (e A a).mpr (.inl (.given t)),lt_of_not_ge fun w ↦ ?_⟩
  · intro A B s
    apply (e _ _).mpr
    exact ((e B _).mp le_rfl).imp_left fun d ↦ d.weaken s le_rfl
  · intro A B
    apply (e _ _).mpr
    rcases (e A _).mp le_rfl with a|a
    · rcases (e B _).mp le_rfl with b|b
      · exact .inl (a.combine b)
      exact .inr (by omega)
    exact .inr (by omega)
  exact bad (((e S l).mp w).resolve_right (lt_irrefl _))

def Entails (T : Tests I) (j : I) (S : Set I) (l : ℕ) :=
  ∀ (G : Type) [Finite G] (u : I → Set G → ℕ) (X : I → Set G),
    (∀ i, StrictMono (u i)) → (∀ i, u i ∅ = 0) → (∀ i, FairDivision.DR (u i)) →
    Partitioned X → Efficient u X → examine T X (contours u X) → Pass u X j S l

theorem entails_iff [Finite I] (S : Set I) (l : ℕ) :
    Entails T j S l ↔ Derives T j S l := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨f,a,b,c⟩ := separate bad
    obtain ⟨G,t,X,x,u,m,z,dr,y,r⟩ := possible_iff.mpr a.single_valid
    have tests : examine T X (contours u X) := by
      apply (r.tests T).mpr
      intro i A d w
      by_cases e : i = j
      · subst i; simpa [single] using b A d w
      simp [single,e]
    have := (r j S l).mp (h G u X m z dr x y tests)
    exact c.not_ge (by simpa [single] using this)
  intro d G _ u X m _ _ x y t
  obtain ⟨p,r,_⟩ := record m X
  exact (r j S l).mpr (d.sound ((r.valid m x.1 y).rows j) ((r.tests T).mp t j))

end FairMany.Deletion
