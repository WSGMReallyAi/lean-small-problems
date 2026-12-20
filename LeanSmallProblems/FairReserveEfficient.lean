module

public import LeanSmallProblems.FairReservePlan

/-! Global optimality follows from minimum sizes at each attained grade.
A challenger need not respect the groups or the designated ownership. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {I G : Type*} [Finite G] {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : I → Bool} {X Y : I × Bool → Set G}

omit [Finite G] in
lemma Plan.fixed (d : Profile D F k) (p : Plan D F k a h X) (f : Feasible Y)
    (w : ∀ i, grades D F i (X i) ≤ grades D F i (Y i)) (j) (e : j ≠ a) :
    grades D F (j,!h j) (Y (j,!h j)) = 0 := by
  have dis (b) : Disjoint (Y (b,h b)) (Y (b,!h b)) :=
    disjoint_left.mpr fun _ u v ↦ (Bool.not_eq_self (h b)).mp (congrArg Prod.snd (f v u))
  have high (b) : 2 ≤ (D b).grade (F b) (h b) (Y (b,h b)) := (p.high b).trans (w _)
  have z : (D a).z ∈ Y (a,!h a) := by
    by_contra no
    exact Nat.not_succ_le_zero 0 ((p.chosen.2.2.1.trans (w _)).trans_eq
      ((d.normal a).other_zero (d.marks a) (dis a) (high a) no))
  apply (d.normal j).other_zero (d.marks j) (dis j) (high j)
  rw [d.common j a]
  exact fun t ↦ e (congrArg Prod.fst (f t z))

lemma Plan.regular_level (d : Profile D F k) (p : Plan D F k a h X)
    (j) (e : j ≠ a) : grades D F (j,h j) (X (j,h j)) = 2 := by
  apply le_antisymm _ (p.high j)
  by_contra! bad
  have t := (top_iff _ _ _ _).mp (show 3 ≤ (D j).grade (F j) (h j) (X (j,h j)) from bad)
  have sub := t.trans (p.regular j e).1
  obtain ⟨x,m⟩ := (ncard_pos (toFinite ((D j).W (h j)))).mp
    (by rw [(d.normal j).wing]; omega)
  exact (sub ⟨(D j).sub _ m,fun u ↦ disjoint_left.mp ((D j).apart (h j)) m u⟩).2 m

theorem Plan.efficient [Finite I] (d : Profile D F k) (p : Plan D F k a h X) (hk : 0 < k) :
    Efficient (value (grades D F)) X := by
  let := Fintype.ofFinite I
  intro Y f t
  have w (i) : grades D F i (X i) ≤ grades D F i (Y i) :=
    (Prod.Lex.toLex_le_toLex.mp (t i)).elim (fun l ↦ l.le) (fun e ↦ e.1.le)
  have fixed := p.fixed d f w
  have lower (i) : (X i).ncard ≤ (Y i).ncard := by
    obtain ⟨j,b⟩ := i
    by_cases e : j = a
    · subst j
      by_cases q : b = h a
      · subst b
        rw [p.chosen.2.1,← (d.normal a).length (!h a)]
        exact ncard_le_ncard ((top_iff _ _ _ _).mp (p.chosen.1.trans (w _)))
      rw [show b = !h a by simp [Bool.eq_not_iff,q],p.chosen.2.2.2]
      exact (d.normal a).first (d.marks a) (p.chosen.2.2.1.trans (w _))
    by_cases q : b = h j
    · subst b
      rw [(p.regular j e).2.1]
      exact (d.normal j).second ((p.high j).trans (w _))
    rw [show b = !h j by simp [Bool.eq_not_iff,q]]
    rcases Prod.Lex.toLex_le_toLex.mp (t (j,!h j)) with l|l
    · exact False.elim ((show ¬ grades D F (j,!h j) (X (j,!h j)) <
        grades D F (j,!h j) (Y (j,!h j)) by rw [fixed j e]; omega) l)
    exact l.2
  have sum : ∑ i, (X i).ncard = ∑ i, (Y i).ncard := by
    apply le_antisymm (Finset.sum_le_sum fun i _ ↦ lower i)
    rw [p.full.sum_sizes,f.sum_sizes]
    exact ncard_le_card _
  have eq (i) := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ ↦ lower i)).mp sum i (Finset.mem_univ _)
  rintro ⟨j,b⟩
  apply Prod.Lex.toLex_le_toLex.mpr
  right
  refine ⟨le_antisymm ?_ (w _), (eq _).ge⟩
  by_cases e : j = a
  · subst j
    by_cases q : b = h a
    · subst b; exact (max_grade _ _ _ _).trans p.chosen.1
    rw [show b = !h a by simp [Bool.eq_not_iff,q]]
    have small : ¬ 2 ≤ grades D F (a,!h a) (Y (a,!h a)) := by
      intro b
      have u := (d.normal a).second b
      rw [← eq,p.chosen.2.2.2] at u; omega
    exact (Nat.le_of_lt_succ (not_le.mp small)).trans p.chosen.2.2.1
  by_cases q : b = h j
  · subst b
    rw [p.regular_level d j e]
    by_contra! r
    have u := ncard_le_ncard ((top_iff (D j) (F j) (h j) (Y (j,h j))).mp r)
    rw [← eq,(d.normal j).length,(p.regular j e).2.1] at u; omega
  rw [show b = !h j by simp [Bool.eq_not_iff,q],fixed j e]
  exact Nat.zero_le _

end FairMany.Reserve
