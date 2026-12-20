module

public import LeanSmallProblems.FairPeriod

/-! A two-person block with a transferable common good. Only private
goods determine the counting thresholds. -/
@[expose] public section
namespace FairMany

open Set

structure PairBlock (G : Type*) (k : ℕ) where
  M : Set G
  W : Bool → Set G
  z : G
  outside : z ∉ M
  size : M.ncard = 4*k+3
  small : ∀ i, (W i).ncard = k+1
  sub : ∀ i, W i ⊆ M
  apart : ∀ i, Disjoint (W i) (W (!i))

namespace PairBlock
variable {G : Type*} {k : ℕ} (P : PairBlock G k) (i : Bool) {A B : Set G}

def T := P.M \ P.W i

noncomputable def count (A : Set G) := (A ∩ P.T i).ncard

/-- Middle bundles hold the entire opposite wing, in addition to
meeting a count threshold one below the high level. -/
def Middle (A : Set G) : Prop := P.W (!i) ⊆ A ∧ 2*k+1 ≤ P.count i A

open Classical in
noncomputable def level (A : Set G) : ℕ :=
  if P.T (!i) ⊆ A then 5
  else if 2 * k + 2 ≤ P.count i A then 4
  else if insert P.z (P.W i) ⊆ A then 3
  else if P.Middle i A then 2
  else if P.W i ⊆ A then 1
  else 0

noncomputable def score (A : Set G) : Extension.Value :=
  toLex (P.level i A, toLex ((A ∩ P.M).ncard,A.ncard))

lemma wing : P.W (!i) ⊆ P.T i :=
  fun _ hx ↦ ⟨P.sub _ hx,fun a ↦ disjoint_left.mp (P.apart i) a hx⟩

lemma wing' : P.W i ⊆ P.T (!i) := by simpa using P.wing (!i)

lemma top (h : P.T (!i) ⊆ A) : P.level i A = 5 := by simp [level,h]

lemma high (h : 2 * k + 2 ≤ P.count i A) : 4 ≤ P.level i A := by
  unfold level
  split
  · decide
  simp

lemma token (h : insert P.z (P.W i) ⊆ A) : 3 ≤ P.level i A := by
  unfold level
  split
  · decide
  split
  · decide
  simp

lemma middle (h : P.Middle i A) : 2 ≤ P.level i A := by
  unfold level
  split
  · decide
  split
  · decide
  split
  · decide
  simp

lemma base (h : P.W i ⊆ A) : 1 ≤ P.level i A := by
  unfold level
  simp only [ite_eq_left h]
  split <;> [decide; skip]
  split <;> [decide; skip]
  split <;> [decide; skip]
  split <;> decide

lemma below_top (h : ¬ P.T (!i) ⊆ A) : P.level i A < 5 := by
  unfold level
  rw [ite_eq_right h]
  split <;> [decide; skip]
  split <;> [decide; skip]
  split <;> [decide; skip]
  split <;> decide

lemma below_high (h : P.level i A < 5) (l : P.count i A < 2 * k + 2) :
    P.level i A < 4 := by
  have x : ¬ P.T (!i) ⊆ A := fun e ↦ (P.top i e).not_lt h
  unfold level
  rw [ite_eq_right x,ite_eq_right l.not_ge]
  split <;> [decide; skip]
  split <;> [decide; skip]
  split <;> decide

open Classical in
lemma peel (h : P.level i A < 4) :
    P.level i A = (if insert P.z (P.W i) ⊆ A then 3
      else if P.Middle i A then 2 else if P.W i ⊆ A then 1 else 0) := by
  have a : ¬ P.T (!i) ⊆ A := fun e ↦ by rw [P.top i e] at h; omega
  have b : ¬ 2 * k + 2 ≤ P.count i A := fun e ↦ h.not_ge (P.high i e)
  unfold level
  rw [ite_eq_right a,ite_eq_right b]

lemma below_token (h : P.level i A < 4) (l : ¬ insert P.z (P.W i) ⊆ A) :
    P.level i A < 3 := by
  rw [P.peel i h,ite_eq_right l]
  split <;> [decide; skip]
  split <;> decide

lemma reach_middle (h : P.level i A < 3) (l : 2 ≤ P.level i A) :
    P.Middle i A ∧ P.level i A = 2 := by
  refine ⟨?_,by omega⟩
  have a : ¬ insert P.z (P.W i) ⊆ A := fun e ↦ h.not_ge (P.token i e)
  rw [P.peel i (by omega : P.level i A < 4),ite_eq_right a] at l
  split at l
  · assumption
  split at l <;> omega

lemma reach_base (h : P.level i A < 4) (l : 1 ≤ P.level i A) :
    P.W i ⊆ A ∨ P.Middle i A := by
  by_cases a : insert P.z (P.W i) ⊆ A
  · exact .inl ((subset_insert _ _).trans a)
  rw [P.peel i h,ite_eq_right a] at l
  split at l
  · exact .inr (by assumption)
  split at l
  · exact .inl (by assumption)
  omega

variable [Finite G]

lemma t_size : (P.T i).ncard = 3*k+2 := by
  have h := ncard_sdiff_add_ncard_of_subset (P.sub i)
  rw [P.size,P.small] at h
  unfold T
  omega

lemma count_mono (h : A ∩ P.M ⊆ B) : P.count i A ≤ P.count i B :=
  ncard_le_ncard fun _ a ↦ ⟨h ⟨a.1,a.2.1⟩,a.2⟩

lemma level_mono (h : A ∩ P.M ⊆ B) (z : P.z ∈ A → P.z ∈ B) :
    P.level i A ≤ P.level i B := by
  have wing : P.W i ⊆ A → P.W i ⊆ B := fun s _ e ↦ h ⟨s e,P.sub i e⟩
  have c := P.count_mono i h
  unfold level
  split
  · rename_i a
    exact (P.top i (A := B) (fun _ x ↦ h ⟨a x,x.1⟩)).ge
  split
  · rename_i a
    exact P.high i (a.trans c)
  split
  · rename_i a
    rw [insert_subset_iff] at a
    exact P.token i (insert_subset_iff.mpr ⟨z a.1,wing a.2⟩)
  split
  · rename_i a
    exact P.middle i ⟨fun _ x ↦ h ⟨a.1 x,P.sub _ x⟩,a.2.trans c⟩
  split
  · exact P.base i (wing (by assumption))
  exact Nat.zero_le _

omit [Finite G] in
lemma gain (h : P.level i A < P.level i B) : P.score i A < P.score i B :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

lemma more (h : A ∩ P.M ⊂ B ∩ P.M) (z : P.z ∈ A → P.z ∈ B) :
    P.score i A < P.score i B := by
  rcases (P.level_mono i (h.1.trans inter_subset_left) z).eq_or_lt with e|l
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr
      (.inl (ncard_lt_ncard h))⟩)
  exact P.gain i l

lemma strict : StrictMono (P.score i) := by
  intro A B h
  have d : A ∩ P.M ⊆ B ∩ P.M := inter_subset_inter h.1 Subset.rfl
  rcases d.eq_or_ssubset with e|s
  · rcases (P.level_mono i (d.trans inter_subset_left) (fun x ↦ h.1 x)).eq_or_lt with f|l
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨f,Prod.Lex.toLex_lt_toLex.mpr
        (.inr ⟨congrArg Set.ncard e,ncard_lt_ncard h⟩)⟩)
    exact P.gain i l
  exact P.more i s (fun x ↦ h.1 x)

end PairBlock
end FairMany
