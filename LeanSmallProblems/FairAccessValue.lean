module

public import LeanSmallProblems.FairAccessPath

/-! Additive size and two coverage bonuses. -/
@[expose] public section
namespace FairMany.Access.Path
open Set

variable {s : ℕ} {B D : Set (Stock s)}

def hit (a : Agent s) (B : Set (Stock s)) : Prop :=
  pin a.1 ∈ B ∨ (B ∩ eligible a).Nonempty

def weight (a : Agent s) := if a = last s then 1 else 2

open Classical in
noncomputable def bonus (a : Agent s) (B : Set (Stock s)) :=
  (if anchor a ∈ B then 4 else 0) + if hit a B then weight a else 0

noncomputable def value (a : Agent s) (B : Set (Stock s)) := B.ncard + bonus a B

lemma hit_mono (a : Agent s) (p : B ⊆ D) (t : hit a B) : hit a D :=
  t.imp (@p _) (fun h ↦ h.mono (inter_subset_inter p Subset.rfl))

lemma bonus_mono (a : Agent s) (p : anchor a ∈ B → anchor a ∈ D)
    (q : hit a B → hit a D) : bonus a B ≤ bonus a D := by
  unfold bonus
  apply Nat.add_le_add <;> split <;> split <;> first | exact le_rfl | exact Nat.zero_le _ | tauto

lemma respects (s : ℕ) : Respects (value (s := s)) own eligible (fun _ ↦ 1) := by
  intro a B D p t m
  refine Nat.add_le_add m (bonus_mono a (fun h ↦ p ⟨h,.inl rfl⟩) ?_)
  rintro (v|v)
  · exact .inl (p ⟨v,.inr rfl⟩)
  have := (ncard_pos (toFinite _)).mpr v
  change min 1 (B ∩ eligible a).ncard ≤ min 1 (D ∩ eligible a).ncard at t
  exact .inr ((ncard_pos (toFinite _)).mp (by omega))

lemma strict (a : Agent s) : StrictMono (value a) := by
  intro B D h
  exact Nat.add_lt_add_of_lt_of_le (ncard_lt_ncard h)
    (bonus_mono a (fun t ↦ h.1 t) (hit_mono a h.1))

lemma zero (a : Agent s) : value a ∅ = 0 := by simp [value,bonus,hit]

lemma hit_insert (a : Agent s) (x : Stock s) :
    hit a (insert x B) ↔ hit a B ∨ pin a.1 = x ∨ x ∈ eligible a := by
  unfold hit
  simp only [Set.Nonempty,mem_inter_iff,mem_insert_iff]
  constructor
  · rintro ((h|h)|⟨y,(rfl|v),t⟩)
    · exact .inr (.inl h)
    · exact .inl (.inl h)
    · exact .inr (.inr t)
    exact .inl (.inr ⟨y,v,t⟩)
  rintro ((h|⟨y,v,t⟩)|h|t)
  · exact .inl (.inr h)
  · exact .inr ⟨y,.inr v,t⟩
  · exact .inl (.inl h)
  exact .inr ⟨x,.inl rfl,t⟩

open Classical in
lemma coverage (P Q R : Prop) (h : P → Q) (n : ℕ) :
    (if Q ∨ R then n else 0) + (if P then n else 0) ≤
      (if P ∨ R then n else 0) + (if Q then n else 0) := by
  by_cases p : P
  · simp [p,h p]
  by_cases q : Q <;> by_cases r : R <;> simp [p,q,r]

lemma dr (a : Agent s) : FairDivision.DR (value a) := by
  classical
  intro B D sub x out
  have v := coverage (anchor a ∈ B) (anchor a ∈ D) (anchor a = x) (fun h ↦ sub h) 4
  have w := coverage (hit a B) (hit a D) (pin a.1 = x ∨ x ∈ eligible a) (hit_mono a sub)
    (weight a)
  have key : bonus a (insert x D) + bonus a B ≤ bonus a (insert x B) + bonus a D := by
    unfold bonus
    simp only [mem_insert_iff,hit_insert]
    simp only [or_comm] at v w ⊢
    omega
  unfold value
  rw [ncard_insert_of_notMem out,ncard_insert_of_notMem (fun t ↦ out (sub t))]
  omega

lemma cap (a : Agent s) (B : Set (Stock s)) : bonus a B ≤ 4 + weight a := by
  unfold bonus
  split <;> split <;> omega

lemma start_hit (a : Agent s) (n : a ≠ first s) : hit a (start a) := by
  rcases a with ⟨i,b⟩
  cases b
  · cases i using Fin.cases with
    | zero => exact False.elim (n rfl)
    | succ j => exact .inr ⟨link j,rfl,j,rfl,.inl rfl⟩
  exact .inl rfl

lemma first_eligible (s : ℕ) : eligible (first s) = ∅ := by
  ext x; simp [eligible,first,eq_comm]

lemma last_eligible (s : ℕ) : eligible (last s) = ∅ := by
  ext x; simp [eligible,last,eq_comm]

lemma start_miss (s : ℕ) : ¬ hit (first s) (start (first s)) := by
  unfold hit; rw [first_eligible]; simp [start,pin,before,first]

lemma start_count (a : Agent s) :
    (start a).ncard = if a = first s then 3 else 2 := by
  rcases a with ⟨i,b⟩
  cases b
  · cases i using Fin.cases with
    | zero =>
      change (start (first s)).ncard = _
      rw [start_first]
      simp [anchor,extra,first,ncard_insert_of_notMem]
    | succ j =>
      rw [start_left]
      simp [anchor,link,first,ncard_insert_of_notMem]
  rw [start_right]
  simp [anchor,pin,first,ncard_insert_of_notMem]

lemma start_bonus (a : Agent s) :
    bonus a (start a) = if a = first s then 4 else 4 + weight a := by
  have h : anchor a ∈ start a := rfl
  by_cases t : a = first s
  · subst a; simp [bonus,h,start_miss]
  simp [bonus,h,start_hit a t,t]

theorem fair (a b : Agent s) : value a (start b) ≤ value a (start a) := by
  by_cases e : a = b
  · subst b; exact le_rfl
  have no : anchor a ∉ start b := e
  have small : bonus a (start b) ≤ 2 := by
    simp only [bonus,ite_eq_right no,zero_add,weight]
    split_ifs <;> omega
  unfold value
  rw [start_count,start_count,start_bonus]
  split_ifs <;> omega

end FairMany.Access.Path
