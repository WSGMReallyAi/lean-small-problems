module

public import LeanSmallProblems.FairFrontierRows
public import LeanSmallProblems.FairCrossCore

/-! Even changing the common floors cannot make the displayed four
rows pass the simultaneous test. The contradiction uses a partial
reallocation, without invoking the existence of a fair point. -/
@[expose] public section
namespace FairMany.CrossMarket
open Set Growing Front

variable {k : ℕ} {F : Player → Set (Item k)}

lemma bound_keys (h : ∀ i, Meets (value k) F (rows k i)) (i : Player) :
    value k i (F i) ≤ value k i {key k i.1} := by
  have g := h (i.1,!i.2) i
  simpa [rows,seat,who] using g

lemma better_key (hk : 2 ≤ k) (i : Player) :
    value k i {key k i.1} < value k i (split k i) := by
  by_cases e : i.2 = true
  · apply beats
    rw [token,split_grade hk]
    simp [e]
  apply strict k i
  simp [split,e,key,tip,ssubset_def]

lemma both (k : ℕ) (a b : Bool) :
    (b,false) ∈ failures (value k) (fun _ ↦ k) (rows k (a,false)) := by
  exact fails (i := (b,false)) (t := who (a,false)) (by simp [who]) (by simp [who])

/-- Keep the second passive observer at the token and use the freed
good as reserve. All other coordinates beat their possible floors. -/
theorem rejects (hk : 2 ≤ k) (h : ∀ i, Meets (value k) F (rows k i)) (a : Bool) :
    ¬ Face (value k) (failures (value k) (fun _ ↦ k)) 1 F {(a,false)}
        (rows k (a,false)) := by
  intro p
  let j : Player := (!a,false)
  have sub : {key k j.1} ⊆ split k j := by simp [split,j]
  obtain ⟨W,⟨f,c,g⟩,e⟩ := reflow_trim (u := value k) (b := 1) (split_part k).1 sub
    (by simp [split_size,j])
  have high (i : Player) (ne : i ≠ j) :
      value k i {key k i.1} < value k i (W i) := (better_key hk i).trans_le (g i ne)
  have w : Move (value k) (failures (value k) (fun _ ↦ k)) 1 F (rows k (a,false)) W := by
    refine ⟨f,c,?_,?_⟩
    · intro i
      by_cases ne : i = j
      · rw [ne,e]
        exact bound_keys h _
      exact (bound_keys h i).trans (high i ne).le
    rintro ⟨b,_|_⟩ off
    · exact (off (both k a b)).elim
    simpa [rows,seat,who] using (high (b,true) (by simp [j])).le
  exact ((bound_keys h (a,false)).trans_lt (high _ (by simp [j]))).ne' (p.exact w)

theorem no_system (hk : 2 ≤ k) (F : Player → Set (Item k)) :
    ¬ System (value k) (failures (value k) (fun _ ↦ k)) 1 F (rows k) :=
  fun h ↦ rejects hk (fun i ↦ (h.row i).base) false (h.row _)

theorem no_peak (hk : 2 ≤ k) :
    ¬ Peak (value k) (failures (value k) (fun _ ↦ k)) 1 (base k) := by
  intro p
  have v := p.maximal (split k) (fun i ↦ (raised hk i).le)
    ⟨_,(split_part k).1,fun _ ↦ le_rfl⟩ (of_individual (all_valid _ _) (lifted hk))
  exact (raised hk (false,false)).not_ge (v _)

end FairMany.CrossMarket
