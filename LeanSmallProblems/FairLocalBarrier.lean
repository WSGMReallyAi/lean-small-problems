module

public import LeanSmallProblems.FairLocalLimit
public import LeanSmallProblems.FairLocalPeel

/-! A strictly increasing instance separates even the localized rank
test from existence. Completing a block gives a very large bonus. -/
@[expose] public section
namespace FairMany.Local.Example
open Set
open Classical in
noncomputable def priority (k : ℕ) (i : Bool) (A : Set (Item k)) :=
  value k (!i) A + if own k i ⊆ A then value k (!i) univ + 1 else 0

lemma grows (k : ℕ) (i : Bool) : StrictMono (priority k i) := by
  intro A B h
  refine Nat.add_lt_add_of_lt_of_le ((good k).2.1 (!i) h) ?_
  split_ifs with a b
  · exact le_rfl
  · exact False.elim (b (a.trans h.1))
  all_goals exact Nat.zero_le _

lemma essential (k : ℕ) (i : Bool) (A : Set (Item k))
    (g : priority k i (own k i) ≤ priority k i A) : own k i ⊆ A := by
  by_contra bad
  have := ((good k).2.1 (!i)).monotone (subset_univ A)
  simp only [priority,Subset.rfl,ite_true,ite_eq_right bad] at g
  omega

lemma disjoint_blocks (k : ℕ) (i : Bool) : Disjoint (own k i) (own k (!i)) :=
  disjoint_left.mpr fun _ a b ↦ (by cases i <;> simp : i ≠ !i) (Eq.trans (Eq.symm a) b)

theorem fair (k : ℕ) :
    Efficient (priority k) (own k) ∧ UniformEF 0 (priority k) (own k) := by
  constructor
  · intro Y y base i
    apply (grows k i).monotone
    intro x a
    exact y (essential k x.1 _ (base x.1) (show x ∈ own k x.1 from rfl)) a
  intro j
  refine ⟨∅,empty_subset _,by simp,fun i ↦ ?_⟩
  rw [sdiff_empty]
  by_cases e : j = i
  · rw [e]
  by_contra! g
  obtain ⟨x,a⟩ := (ncard_pos (s := own k i) (by toFinite_tac)).mp (by rw [count]; omega)
  exact e ((good k).2.2.1.1 (essential k i _ g.le a) a)

lemma lower (k : ℕ) (i : Bool) (x : Item k) (a : x ∈ own k (!i))
    (A : Set (Item k)) (b : A ⊂ own k i) : priority k i A < priority k i {x} := by
  have z := disjoint_iff_inter_eq_empty.mp ((disjoint_blocks k i).mono_left b.1)
  have t : {x} ∩ own k (!i) = {x} := inter_eq_self_of_subset_left
    (singleton_subset_iff.mpr a)
  have lim := ncard_lt_ncard b
  rw [count] at lim
  unfold priority value
  rw [ite_eq_right b.2,z,t,ncard_empty,ncard_singleton,Nat.mul_zero,Nat.mul_one]
  omega

lemma fixed (k : ℕ) (i : Bool) (x : Item k) (a : x ∈ own k (!i)) :
    locked (priority k) i {x} (own k i) := by
  refine ⟨own k,(good k).2.2.1,(fair k).1,rfl,?_⟩
  rintro W ⟨f,c,t⟩
  have kept := essential k (!i) _ (t _ (by cases i <;> simp))
  have sub : W i ⊆ own k i := by
    intro y b
    by_contra n
    have e : y.1 = !i := by
      change y.1 ≠ i at n
      cases i <;> cases g : y.1 <;> simp_all
    exact (by cases i <;> simp : i ≠ !i) (f b (kept e))
  refine lower k i x a _ ⟨sub,fun eq ↦ ?_⟩
  obtain ⟨y,z⟩ := (ncard_pos (by toFinite_tac)).mp c
  by_cases e : y.1 = i
  · exact z i (eq e)
  have g : y.1 = !i := by cases i <;> cases r : y.1 <;> simp_all
  exact z (!i) (kept g)

/-- The family of all singletons is stuck under every peeling order. -/
theorem stuck (k : ℕ) (hk : 0 < k) : ¬ peelable (priority k) k k := by
  intro p
  let S := {A : Set (Item k) | A.ncard = 1}
  obtain ⟨X,b,e⟩ := p S (fun A a ↦ (show A.ncard = 1 from a).le.trans hk)
    ⟨{(true,0)},ncard_singleton _⟩
  obtain ⟨x,rfl⟩ := ncard_eq_one.mp b
  let i := !x.1
  have a : x ∈ own k (!i) := by change x.1 = !i; simp [i]
  have r := e i (own k i) (by simp) (by rw [count]; omega)
    (fixed k i x a) (lower k i x a)
  apply (fail_short (s := 1) (k := k) (d := k) (by decide) hk (count k i) _ r)
  intro A v c
  exact ⟨c,lower k i x a A ⟨v,fun z ↦ by
    have := ncard_le_ncard z; rw [count] at this; omega⟩,v⟩

/-- Adding actual residual claims removes the entire obstruction
in this second example. -/
theorem uncontested (k : ℕ) (i : Bool) {X B : Set (Item k)} (x : X.ncard ≤ k)
    (big : k < B.ncard) (low : ∀ A, A ⊂ B → priority k i A < priority k i X) :
    ¬ contested (priority k) k i X B := by
  rintro ⟨Y,p,po,rfl,_,want⟩
  have complete : ∃ j, own k j ⊆ Y j := by
    by_contra! no
    have strict (j) : priority k j (Y j) < priority k j (own k j) :=
      lt_of_not_ge fun g ↦ no j (essential k j _ g)
    exact (strict i).not_ge (po _ (good k).2.2.1.1 (fun j ↦ (strict j).le) i)
  have eq : Y i = own k i := by
    obtain ⟨j,t⟩ := complete
    by_cases e : j = i
    · subst j
      apply Subset.antisymm _ t
      by_contra n
      have g := essential k i X (low _ ⟨t,n⟩).le
      have := ncard_le_ncard g
      rw [count] at this
      omega
    have sub : Y i ⊆ own k i := by
      intro y b
      have ne : y.1 ≠ j := fun g ↦ e (p.1 (t g) b)
      change y.1 = i
      cases i <;> cases j <;> cases v : y.1 <;> simp_all
    exact eq_of_subset_of_ncard_le sub (by rw [count]; omega)
  obtain ⟨x,a⟩ := (ncard_pos (s := Y i) (by toFinite_tac)).mp (by omega)
  obtain ⟨q,g,_⟩ := want {x} (singleton_subset_iff.mpr a)
    (by rw [ncard_singleton,eq,count]; omega)
  have ne : q ≠ i := by
    rintro rfl
    exact g.not_ge ((grows k _).monotone (singleton_subset_iff.mpr a))
  have kept : own k q ⊆ Y q := by
    intro y b
    obtain ⟨j,c⟩ := p.2 y
    have f : j ≠ i := by
      rintro rfl
      rw [eq] at c
      exact ne ((good k).2.2.1.1 b c)
    have : j = q := by cases i <;> cases j <;> cases q <;> simp_all
    rwa [← this]
  have v := essential k q {x} (((grows k q).monotone kept).trans g.le)
  exact ne ((good k).2.2.1.1 (show x ∈ own k q from by
    obtain ⟨y,b⟩ := (ncard_pos (s := own k q) (by toFinite_tac)).mp (by rw [count]; omega)
    rwa [← mem_singleton_iff.mp (v b)]) (eq ▸ a))

end FairMany.Local.Example
