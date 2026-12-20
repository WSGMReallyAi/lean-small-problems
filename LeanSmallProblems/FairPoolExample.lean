module

public import LeanSmallProblems.FairPoolWidth
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! A family in which every group must participate in a profitable change
of demands, even starting from an envy-free allocation. -/
@[expose] public section
namespace FairMany.Pool.Example
open Set Function

abbrev Agent (n : ℕ) := Fin n ⊕ Fin (n + 1)
abbrev Stock (n : ℕ) :=
  (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin (2 * (n + 1)))

def C (n : ℕ) : Set (Stock n) := range Sum.inl
def initial (n : ℕ) : Agent n → Set (Stock n)
  | .inl i => range fun j ↦ Sum.inl (i,j)
  | .inr i => range fun j ↦ Sum.inr (i,j)

variable {n : ℕ}

def quota : Agent n → ℕ
  | .inl _ => n + 1
  | .inr _ => n

noncomputable def hit (i : Agent n) (B : Set (Stock n)) : ℕ :=
  if units (C n) quota i B = quota i then 1 else 0

noncomputable def bonus (i : Agent n) (B : Set (Stock n)) :=
  (quota i + 1) * hit i B

noncomputable def value (i : Agent n) (B : Set (Stock n)) := B.ncard + bonus i B

lemma quota_bound (i : Agent n) : n ≤ quota i ∧ quota i ≤ n + 1 := by
  cases i <;> simp [quota]

lemma size_C : (C n).ncard = n * (n + 1) := by
  rw [C,ncard_range_of_injective Sum.inl_injective,Nat.card_prod,Nat.card_fin,Nat.card_fin]

lemma size_left (i : Fin n) : (initial n (.inl i)).ncard = n + 1 := by
  rw [initial,ncard_range_of_injective (by intro x y h; simpa using h),Nat.card_fin]

lemma size_right (i : Fin (n + 1)) : (initial n (.inr i)).ncard = 2 * (n + 1) := by
  rw [initial,ncard_range_of_injective (by intro x y h; simpa using h),Nat.card_fin]

lemma left_in (i : Fin n) : initial n (.inl i) ⊆ C n := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

lemma right_out (i : Fin (n + 1)) : Disjoint (initial n (.inr i)) (C n) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  cases h

theorem full (n : ℕ) : Partitioned (initial n) := by
  constructor
  · intro i j x a b
    cases i <;> cases j <;> obtain ⟨s,rfl⟩ := a <;> obtain ⟨t,h⟩ := b <;>
      cases h <;> rfl
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact ⟨.inl i,j,rfl⟩
  exact ⟨.inr i,j,rfl⟩

lemma bonus_mono (i : Agent n) {B D : Set (Stock n)}
    (h : units (C n) quota i B ≤ units (C n) quota i D) : bonus i B ≤ bonus i D := by
  have t : units (C n) quota i D ≤ quota i := min_le_left _ _
  unfold bonus hit
  apply Nat.mul_le_mul_left
  split <;> split <;> omega

lemma substitutes (n : ℕ) :
    Substitutes (value (n := n)) (fun _ ↦ ∅) (C n) quota :=
  fun i _ _ _ h m ↦ Nat.add_le_add m (bonus_mono i h)

lemma strict (i : Agent n) : StrictMono (value i) := by
  intro B D h
  have m := ncard_le_ncard (inter_subset_inter h.1 (Subset.refl (C n)))
  exact Nat.add_lt_add_of_lt_of_le (ncard_lt_ncard h)
    (bonus_mono i (min_le_min le_rfl m))

lemma hit_left (i : Agent n) (j : Fin n) : hit i (initial n (.inl j)) = 1 := by
  have := (quota_bound i).2
  simp [hit,units,inter_eq_self_of_subset_left (left_in j),size_left,min_eq_left this]

lemma hit_right (hn : 0 < n) (i : Agent n) (j : Fin (n + 1)) :
    hit i (initial n (.inr j)) = 0 := by
  have := (quota_bound i).1
  simp [hit,units,disjoint_iff_inter_eq_empty.mp (right_out j),
    show 0 ≠ quota i by omega]

theorem fair (hn : 0 < n) (i j : Agent n) :
    value i (initial n j) ≤ value i (initial n i) := by
  cases i <;> cases j <;>
    simp [value,bonus,hit_left,hit_right hn,size_left,size_right,quota] <;> omega

end FairMany.Pool.Example
