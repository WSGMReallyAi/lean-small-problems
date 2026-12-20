module

public import LeanSmallProblems.FairAccessChain

/-! The s+1 bound is attained with capacity two, even for normalized
diminishing returns and an envy-free initial allocation. -/
@[expose] public section
namespace FairMany.Access.Path
open Set

variable {s : ℕ}

lemma finish_count (a : Agent s) :
    (finish a).ncard = if a = last s then 3 else 2 := by
  rcases a with ⟨i,b⟩
  cases b
  · rw [finish_left]
    simp [anchor,pin,last,ncard_insert_of_notMem]
  cases i using Fin.lastCases with
  | last =>
    change (finish (last s)).ncard = _
    rw [finish_last]
    simp [anchor,extra,last,ncard_insert_of_notMem]
  | cast j =>
    rw [finish_right]
    simp [anchor,link,last,ncard_insert_of_notMem]

lemma finish_hit (a : Agent s) (n : a ≠ last s) : hit a (finish a) := by
  rcases a with ⟨i,b⟩
  cases b
  · exact .inl rfl
  cases i using Fin.lastCases with
  | last => exact False.elim (n rfl)
  | cast j => exact .inr ⟨link j,rfl,j,rfl,.inr rfl⟩

lemma finish_bonus (a : Agent s) :
    bonus a (finish a) = if a = last s then 4 else 4 + weight a := by
  have h : anchor a ∈ finish a := rfl
  by_cases t : a = last s
  · subst a
    have miss : ¬ hit (last s) (finish (last s)) := by
      unfold hit; rw [last_eligible]; simp [finish,pin,after,last]
    simp [bonus,h,miss]
  simp [bonus,h,finish_hit a t,t]

lemma gain (a : Agent s) :
    value a (finish a) = value a (start a) + if a = first s then 1 else 0 := by
  unfold value
  rw [finish_bonus,start_bonus,finish_count,start_count]
  have n : first s ≠ last s := by simp [first,last]
  unfold weight
  split_ifs <;> first | omega | grind

theorem improves (s : ℕ) : ¬ Efficient value (start (s := s)) := by
  intro po
  have t := po finish (final_full s).1 (fun a ↦ by rw [gain]; omega) (first s)
  rw [gain,ite_eq_left rfl] at t
  omega

theorem sharp (s : ℕ) :
    Partitioned (start (s := s)) ∧
    (∀ a : Agent s, StrictMono (value a) ∧ value a ∅ = 0 ∧ FairDivision.DR (value a)) ∧
    Respects (value (s := s)) own eligible (fun _ ↦ 1) ∧
    Pool.Private (own (s := s)) Prod.fst ∧
    (∀ i j : Agent s, Disjoint (own i) (eligible j)) ∧
    (∀ i : Agent s, (eligible i).Subsingleton) ∧
    (links s).card = s ∧ Flow.Shared eligible Prod.fst (links s) ∧
    (∀ i : Row s, Pool.load Prod.fst (fun _ : Agent s ↦ 1) i = 2) ∧
    (∀ i j : Agent s, value i (start j) ≤ value i (start i)) ∧
    Tests value (own (s := s)) eligible (fun _ ↦ 1) Prod.fst start s ∧
    ¬ Efficient value (start (s := s)) :=
  ⟨full s,fun a ↦ ⟨strict a,zero a,dr a⟩,respects s,private_rows s,separate,single,
    stock_size s,shared s,load,fair,passes s,improves s⟩

end FairMany.Access.Path
