module

public import LeanSmallProblems.FairMany
public import Mathlib.Tactic.Linarith

/-! Ordinal interpolation with prescribed intervals. Both ties and
strict comparisons are preserved, with one common denominator.
Specialization to the number of goods. -/
@[expose] public section
namespace FairMany.Scale
open Set

variable {G R S : Type*} [LinearOrder R] [LinearOrder S] {u : Set G → R}
  {v : Set G → S} {A B C : Set G} {a b : Set G → ℕ} {k L : ℕ}

/-- Comparisons in both directions, including ties. -/
def Same (u : Set G → R) (v : Set G → S) := ∀ A B, u A ≤ u B ↔ v A ≤ v B

lemma Same.lt (h : Same u v) : u A < u B ↔ v A < v B :=
  lt_iff_not_ge.trans ((not_congr (h B A)).trans lt_iff_not_ge.symm)

lemma Same.strict (h : Same u v) (hu : StrictMono u) : StrictMono v :=
  fun _ _ e ↦ h.lt.mp (hu e)

def Compatible (u : Set G → R) (a b : Set G → ℕ) :=
  (∀ A B, u A ≤ u B → a A ≤ b B) ∧ (∀ A B, u A < u B → a A < b B)

def Inside (a b : Set G → ℕ) (L : ℕ) (v : Set G → ℕ) :=
  ∀ A, L * a A ≤ v A ∧ v A ≤ L * b A

lemma necessary {v : Set G → ℕ} (h : Same u v) (c : Inside a b L v) (l : 0 < L) :
    Compatible u a b := by
  constructor
  · intro A B g
    exact Nat.le_of_mul_le_mul_left ((c A).1.trans (((h _ _).mp g).trans (c B).2)) l
  intro A B g
  exact Nat.lt_of_mul_lt_mul_left ((c A).1.trans_lt ((h.lt.mp g).trans_le (c B).2))

def between (u : Set G → R) (A B : Set G) :=
  {C | u A < u C ∧ u C ≤ u B}

variable [Finite G]

lemma grows (e : u B < u C) :
    (between u A B).ncard < (between u A C).ncard ∨ u B < u A := by
  by_cases t : u B < u A
  · exact .inr t
  apply Or.inl
  have s : between u A B ⊂ between u A C := by
    refine ⟨fun _ g ↦ ⟨g.1,g.2.trans e.le⟩,?_⟩
    intro sub
    exact e.not_ge (sub (a := C) ⟨(le_of_not_gt t).trans_lt e,le_rfl⟩).2
  exact ncard_lt_ncard s

/-- The denominator does not depend on the agent or the desired bounds. -/
noncomputable def width (G : Type*) := Nat.card (Set G) + 1

theorem interpolate (h : Compatible u a b) :
    ∃ v : Set G → ℕ, Same u v ∧ Inside a b (width G) v := by
  let y (A B : Set G) := width G * a A + (between u A B).ncard
  have p B : ∃ A, u A ≤ u B ∧ ∀ C, u C ≤ u B → y C B ≤ y A B := by
    obtain ⟨A,e,r⟩ := Set.Finite.exists_maximalFor (fun D ↦ y D B)
      {D | u D ≤ u B} (by toFinite_tac) ⟨B,le_rfl⟩
    exact ⟨A,e,fun _ z ↦ le_of_not_gt fun t ↦ t.not_ge (r z t.le)⟩
  choose f m x using p
  let v B := y (f B) B
  have mono (B C) (e : u B ≤ u C) : v B ≤ v C := by
    have d : between u (f B) B ⊆ between u (f B) C := fun _ g ↦ ⟨g.1,g.2.trans e⟩
    exact le_trans (Nat.add_le_add_left (ncard_le_ncard d) _) (x _ _ ((m B).trans e))
  refine ⟨v,fun B C ↦ ⟨mono B C,fun w ↦ le_of_not_gt fun e ↦ ?_⟩,?_⟩
  · have d := (grows (A := f C) e).resolve_right (m C).not_gt
    exact (lt_of_lt_of_le (Nat.add_lt_add_left d _) (x _ _ ((m C).trans e.le))).not_ge w
  intro B
  refine ⟨le_trans (Nat.le_add_right _ _) (x B B le_rfl),?_⟩
  rcases (m B).eq_or_lt with z|z
  · have e : between u (f B) B = ∅ := eq_empty_of_forall_notMem fun _ g ↦
      g.1.not_ge (g.2.trans z.ge)
    simp only [v,y,e,ncard_empty,add_zero]
    exact Nat.mul_le_mul_left _ (h.1 _ _ z.le)
  have d := Nat.mul_le_mul_left (width G) (h.2 _ _ z)
  rw [Nat.mul_succ] at d
  have t := ncard_le_ncard (subset_univ (between u (f B) B))
  rw [ncard_univ] at t
  exact le_trans (Nat.add_le_add_left (t.trans (Nat.le_succ _)) _) d

theorem interpolate_iff :
    (∃ v : Set G → ℕ, Same u v ∧ Inside a b (width G) v) ↔ Compatible u a b := by
  refine ⟨?_,interpolate⟩
  rintro ⟨_,s,c⟩
  exact necessary s c (Nat.succ_pos _)

/-- Only comparisons between sizes differing by exactly k. -/
def Gap (u : Set G → R) (k : ℕ) :=
  ∀ C A : Set G, C.ncard + k = A.ncard → u C ≤ u A

omit [Finite G] in
lemma Gap.more (h : Gap u k) (hu : StrictMono u) (d : B.ncard + k < A.ncard) :
    u B < u A := by
  obtain ⟨C,s,t⟩ := exists_subset_card_eq d.le
  have ne : C ≠ A := fun e ↦ d.ne (t.symm.trans (congrArg Set.ncard e))
  exact (h _ _ t.symm).trans_lt (hu (ssubset_of_subset_of_ne s ne))

lemma Gap.calibrate (h : Gap u k) (hu : StrictMono u) :
    ∃ v : Set G → ℕ, Same u v ∧
      Inside Set.ncard (fun A ↦ A.ncard + k) (width G) v := by
  apply interpolate
  constructor
  · exact fun A B g ↦ le_of_not_gt fun d ↦ g.not_gt (h.more hu d)
  intro A B g
  apply lt_of_not_ge
  intro d
  rcases d.eq_or_lt with t|t
  · exact g.not_ge (h _ _ t)
  exact g.not_ge (h.more hu t).le

end FairMany.Scale
