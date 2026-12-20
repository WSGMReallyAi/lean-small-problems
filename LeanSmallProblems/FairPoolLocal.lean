module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LeanSmallProblems.FairPoolFill

/-! Local tests with one numerical supply constraint, independent
of the number of interchangeable goods. -/
@[expose] public section
namespace FairMany.Pool
open Set Function

variable {A G V I : Type*} [LinearOrder V] [Fintype A] {u : A → Set G → V}
  {P : A → Set G} {C : Set G} {q : A → ℕ} {X Y : A → Set G} {g : A → I} {d : ℕ}

def Private (P : A → Set G) (g : A → I) :=
  ∀ ⦃i j x⦄, x ∈ P i → x ∈ P j → g i = g j

def Tests (u : A → Set G → V) (P : A → Set G) (C : Set G) (q : A → ℕ)
    (g : A → I) (X : A → Set G) (n : ℕ) :=
  ∀ (S : Finset I), S.card ≤ n → ∀ Y : A → Set G,
    (∀ i, g i ∉ S → Y i = X i) → Feasible (fun i ↦ Y i ∩ P i) →
    demand C q Y ≤ C.ncard → (∀ i, u i (X i) ≤ u i (Y i)) → Flow.Stable u X Y

open Classical in
noncomputable def load (g : A → I) (v : A → ℕ) (j : I) :=
  ∑ i : A with g i = j, v i

noncomputable def usage (g : A → I) (C : Set G) (q : A → ℕ)
    (X : A → Set G) (j : I) := load g (fun i ↦ units C q i (X i)) j

open Classical in
noncomputable def cut (g : A → I) (X Y : A → Set G) (S : Finset I) (i : A) :=
  if g i ∈ S then Y i else X i

variable [Finite I]

omit [Finite I] in
lemma load_sum [Fintype I] (v : A → ℕ) : ∑ j, load g v j = ∑ i, v i := by
  classical
  exact Finset.sum_fiberwise _ g v

lemma cut_change (S : Finset I) :
    (demand C q (cut g X Y S) : ℤ) - demand C q X =
      ∑ j ∈ S, ((usage g C q Y j : ℤ) - usage g C q X j) := by
  classical
  let := Fintype.ofFinite I
  unfold demand
  rw [← load_sum (g := g),← load_sum (g := g) (fun i ↦ units C q i (X i))]
  have un : Finset.univ.filter (· ∈ S) = S := by ext; simp
  rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  conv_rhs => rw [← un,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have same : usage g C q (cut g X Y S) j =
      if j ∈ S then usage g C q Y j else usage g C q X j := by
    unfold usage load
    rw [← Finset.sum_ite_irrel]
    apply Finset.sum_congr rfl
    intro i h
    by_cases e : j ∈ S <;> simp [cut,(Finset.mem_filter.mp h).2,e]
  change (usage g C q (cut g X Y S) j : ℤ) - usage g C q X j = _
  rw [same]
  split <;> simp

lemma decompose (pr : Private P g) (p : Feasible X) (y : Feasible Y)
    (cx : demand C q X ≤ C.ncard) (cy : demand C q Y ≤ C.ncard)
    (bound : ∀ j, usage g C q X j ≤ d ∧ usage g C q Y j ≤ d)
    (test : Tests u P C q g X (width d))
    (pay : ∀ i, u i (X i) ≤ u i (Y i)) : Flow.Stable u X Y := by
  classical
  let := Fintype.ofFinite I
  let f (j) := (usage g C q Y j : ℤ) - usage g C q X j
  have all (S : Finset I) (cap : demand C q (cut g X Y S) ≤ C.ncard) :
      Flow.Stable u X (cut g X Y S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases sm : S.card ≤ width d
      · apply test S sm _ (fun i h ↦ by simp [cut,h]) _ cap
        · intro i
          by_cases e : g i ∈ S <;> simp [cut,e,pay]
        intro i j x l r
        have e := pr l.2 r.2
        have a := l.1
        have b := r.1
        unfold cut at a b
        rw [e] at a
        by_cases h : g j ∈ S
        · rw [ite_eq_left h] at a b
          exact y a b
        rw [ite_eq_right h] at a b
        exact p a b
      have ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨T,ts,nt,sz,between⟩ := piece (f := f) (d := d)
        (fun i _ ↦ by have := bound i; unfold f; omega) ne
      have lt : T ⊂ S := ⟨ts,fun h ↦ by have := Finset.card_le_card h; omega⟩
      have rt : S \ T ⊂ S := by
        obtain ⟨i,h⟩ := nt
        exact ⟨Finset.sdiff_subset,fun e ↦ (Finset.mem_sdiff.mp (e (ts h))).2 h⟩
      have change (R : Finset I) : (demand C q (cut g X Y R) : ℤ) - demand C q X =
          ∑ j ∈ R, f j := cut_change R
      have := change S
      have := change T
      have := change (S \ T)
      have := Finset.sum_sdiff (f := f) ts
      unfold Between at between
      apply Flow.join_stable (ih T lt (by omega)) (ih _ rt (by omega))
      intro i
      by_cases h : g i ∈ T
      · left; simp [cut,h,ts h]
      right; simp [cut,h]
  have eq : cut g X Y Finset.univ = Y := by funext i; simp [cut]
  simpa only [eq] using all Finset.univ (by rwa [eq])

end FairMany.Pool
